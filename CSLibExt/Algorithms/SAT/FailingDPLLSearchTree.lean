/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth
public import Mathlib.Logic.Function.Basic

/-!
# Failing DPLL search trees give tree-like resolution refutations

A finite failing search tree for a CNF formula, rooted at the empty assignment and with $s$
conflict leaves, gives a tree-like resolution refutation of size at most $2s(n+1)-1$, where
$n$ counts the distinct variables of the formula. The search may branch or propagate units;
no particular choice of decision or unit is required. Although the proof system allows
weakening, the construction uses only input clauses and resolution.

## References

- Jakob Nordström, *On the Interplay Between Proof Complexity and SAT Solving*, ACM SIGLOG
  News 2(3), 2015, 19–44, §3 (DPLL, unit propagation, and tree-like resolution).
  https://jakobnordstrom.se/docs/publications/InterplayProofCplxSAT.pdf
- Paul Beame, Henry Kautz, and Ashish Sabharwal, *Towards Understanding and Harnessing the
  Potential of Clause Learning*, Journal of Artificial Intelligence Research 22, 2004,
  319–351, §1 (the conversion of DPLL traces to tree-like resolution proofs).
  https://arxiv.org/abs/1107.0044

The explicit bound follows the roadmap's argument: give each unit step an implicit conflict
leaf for the opposite value, then work upwards, resolving or keeping a child's derivation.
-/

public section

namespace Cslib.Algorithms.SAT.DPLL

open Cslib.Logic.LegacyPL

/-- **Failing DPLL search subtree.** A finite search subtree for `F`, indexed by its root
assignment (with `none` for unset variables) and number of conflict leaves. A conflict leaf
exhibits an input clause with all literals false. A decision on an unset variable has two
children, one at each Boolean value, and adds their leaf counts. Unit propagation assigns
an unset variable to satisfy a literal of an input clause whose other distinct literals are
already false. It keeps the leaf count of its only child. -/
inductive FailingDPLLTree (F : CNF) : (Nat → Option Bool) → Nat → Type
  /-- A conflict leaf witnesses an input clause all of whose literals are false. -/
  | conflict {a : Nat → Option Bool} (C : CNFClause) (hC : C ∈ F)
      (hfalse : ∀ l ∈ C, a l.1 = some (!l.2)) : FailingDPLLTree F a 1
  /-- A decision tries both values of a variable that is not yet assigned. -/
  | branch {a : Nat → Option Bool} {s₀ s₁ : Nat} (x : Nat) (hx : a x = none)
      (t₀ : FailingDPLLTree F (Function.update a x (some false)) s₀)
      (t₁ : FailingDPLLTree F (Function.update a x (some true)) s₁) :
      FailingDPLLTree F a (s₀ + s₁)
  /-- The chosen literal is the only distinct literal of the reason clause not yet false. -/
  | unit {a : Nat → Option Bool} {s : Nat} (x : Nat) (b : Bool) (hx : a x = none)
      (C : CNFClause) (hC : C ∈ F) (hlit : (x, b) ∈ C)
      (hfalse : ∀ l ∈ C, l ≠ (x, b) → a l.1 = some (!l.2))
      (t : FailingDPLLTree F (Function.update a x (some b)) s) : FailingDPLLTree F a s

private theorem leaf_count_pos {F : CNF} {a : Nat → Option Bool} {s : Nat}
    (t : FailingDPLLTree F a s) : 0 < s := by
  induction t with
  | conflict => decide
  | branch _ _ _ _ ih₀ ih₁ => omega
  | unit _ _ _ _ _ _ _ _ ih => exact ih

-- Undoing an assignment can lose falsification only for the literal opposite to that assignment.
private theorem false_of_update {a : Nat → Option Bool} {x : Nat} {b : Bool}
    {l : Nat × Bool} (h : Function.update a x (some b) l.1 = some (!l.2))
    (hne : l ≠ (x, !b)) : a l.1 = some (!l.2) := by
  rcases l with ⟨y, c⟩
  by_cases hy : y = x
  · subst y
    cases b <;> cases c <;> simp_all
  · simpa only [Function.update_of_ne hy] using h

-- The missing child of a unit step falsifies the input clause that triggered propagation.
private theorem false_at_opposite {a : Nat → Option Bool} {x : Nat} {b : Bool}
    {C : CNFClause} (hx : a x = none)
    (hfalse : ∀ l ∈ C, l ≠ (x, b) → a l.1 = some (!l.2)) :
    ∀ l ∈ C, Function.update a x (some (!b)) l.1 = some (!l.2) := by
  intro l hl
  by_cases heq : l = (x, b)
  · subst l
    exact Function.update_self ..
  · have hf := hfalse l hl heq
    have hne : l.1 ≠ x := by
      intro h
      rw [h, hx] at hf
      cases hf
    rwa [Function.update_of_ne hne]

-- A clause from either child can be kept if its pivot is absent; otherwise resolve them.
private theorem resolve_or_reuse {F : CNF} {a : Nat → Option Bool} {x : Nat}
    {C₀ C₁ : CNFClause} (r₀ : F.ResolutionTree C₀) (r₁ : F.ResolutionTree C₁)
    (h₀ : ∀ l ∈ C₀, Function.update a x (some false) l.1 = some (!l.2))
    (h₁ : ∀ l ∈ C₁, Function.update a x (some true) l.1 = some (!l.2)) :
    ∃ C, ∃ r : F.ResolutionTree C, (∀ l ∈ C, a l.1 = some (!l.2)) ∧
      r.proofSize + 1 ≤ (r₀.proofSize + 1) + (r₁.proofSize + 1) := by
  by_cases hp₀ : (x, true) ∈ C₀
  · by_cases hp₁ : (x, false) ∈ C₁
    · refine ⟨_, .resolve x r₀ r₁ hp₀ hp₁, ?_, ?_⟩
      · intro l hl
        rcases CNFClause.mem_resolvent.mp hl with ⟨hm, hne⟩ | ⟨hm, hne⟩
        · exact false_of_update (h₀ l hm) hne
        · exact false_of_update (h₁ l hm) hne
      · simp only [CNF.ResolutionTree.proofSize]
        omega
    · exact ⟨C₁, r₁, fun l hl ↦ false_of_update (h₁ l hl) (ne_of_mem_of_not_mem hl hp₁),
        by omega⟩
  · exact ⟨C₀, r₀, fun l hl ↦ false_of_update (h₀ l hl) (ne_of_mem_of_not_mem hl hp₀),
      by omega⟩

private def remaining (F : CNF) (a : Nat → Option Bool) : Finset Nat :=
  F.vars.filter fun x ↦ a x = none

private theorem remaining_update (F : CNF) (a : Nat → Option Bool) (x : Nat) (b : Bool) :
    remaining F (Function.update a x (some b)) = (remaining F a).erase x := by
  ext y
  by_cases hy : y = x
  · subst y
    simp [remaining]
  · simp [remaining, hy]

-- Each original leaf budgets itself and at most one implicit leaf per remaining variable.
-- A binary resolution node consumes the sum of the two child budgets in the `proofSize + 1` metric.
private theorem exists_bounded_derivation {F : CNF} {a : Nat → Option Bool} {s : Nat}
    (t : FailingDPLLTree F a s) :
    ∃ C, ∃ r : F.ResolutionTree C, (∀ l ∈ C, a l.1 = some (!l.2)) ∧
      r.proofSize + 1 ≤ 2 * (s * ((remaining F a).card + 1)) := by
  induction t with
  | @conflict a C hC hfalse =>
    refine ⟨C, .ax hC, hfalse, ?_⟩
    simp only [CNF.ResolutionTree.proofSize, Nat.one_mul]
    omega
  | @branch a s₀ s₁ x _ _ _ ih₀ ih₁ =>
    obtain ⟨C₀, r₀, h₀, hsize₀⟩ := ih₀
    obtain ⟨C₁, r₁, h₁, hsize₁⟩ := ih₁
    obtain ⟨C, r, hC, hr⟩ := resolve_or_reuse r₀ r₁ h₀ h₁
    rw [remaining_update] at hsize₀ hsize₁
    have hmono (k : Nat) :
        k * (((remaining F a).erase x).card + 1) ≤ k * ((remaining F a).card + 1) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_succ Finset.card_erase_le)
    refine ⟨C, r, hC, ?_⟩
    rw [Nat.add_mul]
    have hbound₀ := hmono s₀
    have hbound₁ := hmono s₁
    omega
  | @unit a s x b hx C hC hlit hfalse child ih =>
    obtain ⟨D, r, hD, hsize⟩ := ih
    have hopp := false_at_opposite hx hfalse
    have hmem : x ∈ remaining F a :=
      Finset.mem_filter.mpr ⟨CNF.mem_vars.mpr ⟨C, hC, b, hlit⟩, hx⟩
    have hcard := Finset.card_erase_add_one hmem
    have hpos := leaf_count_pos child
    have hbound :
        (CNF.ResolutionTree.ax hC).proofSize + 1 + (r.proofSize + 1) ≤
          2 * (s * ((remaining F a).card + 1)) := by
      rw [remaining_update, hcard] at hsize
      simp only [CNF.ResolutionTree.proofSize, Nat.mul_add, Nat.mul_one]
      omega
    cases b
    · obtain ⟨E, p, hE, hp⟩ := resolve_or_reuse r (.ax hC) hD hopp
      exact ⟨E, p, hE, hp.trans (by rwa [Nat.add_comm])⟩
    · obtain ⟨E, p, hE, hp⟩ := resolve_or_reuse (.ax hC) r hopp hD
      exact ⟨E, p, hE, hp.trans hbound⟩

/-- **Size bound for a refutation from a failing DPLL search tree.** If a CNF formula `F`
has a failing DPLL search tree from the empty partial assignment with $s$ conflict leaves
(not counting the omitted children of unit propagations), then there is a tree-like resolution
refutation of `F` with at most $2s(n+1)-1$ nodes, where $n$ is the number of distinct variables
occurring in `F`. A refutation derives the empty clause, and its nodes count all occurrences
of input clauses and inferences. The empty-clause conflict at the root is allowed, including
when $n=0$. No separate unsatisfiability hypothesis is needed.

See Jakob Nordström, *On the Interplay Between Proof Complexity and SAT Solving*, §3, and
Paul Beame, Henry Kautz, and Ashish Sabharwal, *Towards Understanding and Harnessing the
Potential of Clause Learning*, §1. The explicit constant is from counting the expanded tree. -/
theorem exists_bounded_resolution_refutation {F : CNF} {s : Nat}
    (t : FailingDPLLTree F (fun _ ↦ none) s) :
    ∃ r : F.ResolutionTree [], r.proofSize ≤ 2 * s * (F.vars.card + 1) - 1 := by
  obtain ⟨C, r, hC, hr⟩ := exists_bounded_derivation t
  have hemp : C = [] := List.eq_nil_iff_forall_not_mem.mpr fun l hl ↦ by
    have h := hC l hl
    cases h
  subst C
  refine ⟨r, ?_⟩
  simp [remaining] at hr
  rw [Nat.mul_assoc]
  omega

end Cslib.Algorithms.SAT.DPLL
