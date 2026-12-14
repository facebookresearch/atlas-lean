/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.TableauSatisfiability

/-!
# Tests for tableau expansion preserving satisfiability

* For the empty set, the unlabelled root is a tableau, and the theorem gives a satisfiable branch.
* For `{P ∨ Q}`, one beta step at the end of the initial chain gives a tableau with the leaves
  `[false, false]` (with `P` on its path) and `[false, true]` (with `Q`). A valuation making `P`
  false and `Q` true satisfies `P ∨ Q`; it satisfies the formulas on the path to `[false, true]`
  but not on the path to `[false, false]`, and the theorem turns the satisfiable path back into a
  satisfying valuation of `{P ∨ Q}`.
* For `{P ∧ ¬P}`, one alpha step gives a tableau with the leaf `[false, false, false]`, on whose
  path `P` and `¬P` lie; no valuation satisfies them, and none satisfies `{P ∧ ¬P}`.
-/

@[expose] public section

namespace CSLibExtTest.Logics.Propositional.TableauSatisfiabilityTests

open Cslib.Logic.PL.Tableau

/-- The atom `P`. -/
abbrev P : Formula ℕ := .atom 0
/-- The atom `Q`. -/
abbrev Q : Formula ℕ := .atom 1

/-! ### The empty set -/

/-- The unlabelled root is a tableau for the empty set. -/
theorem seed_nil_isTableau : (propositionalTableau ℕ).IsTableau ∅ (Tree.seed []) :=
  ⟨[], List.nodup_nil, by simp, .refl⟩

/-- So the theorem gives a branch whose formulas are satisfiable. -/
example : ∃ path, (Tree.seed ([] : List (Formula ℕ))).IsBranch path ∧
    ∃ v : ℕ → Bool, ∀ F, (Tree.seed []).HasOn path F → F.evalBool v = true :=
  (satisfiable_iff_exists_branch_satisfiable seed_nil_isTableau).mp ⟨fun _ => false, by simp⟩

/-! ### A beta step -/

/-- The address `[false]` is the leaf of the initial chain for a one-element list. -/
theorem isLeaf_seed_singleton (F : Formula ℕ) : (Tree.seed [F]).IsLeaf [false] := by
  refine ⟨(Tree.isNode_seed _ _).mpr ⟨1, le_rfl, rfl⟩, ?_, ?_⟩ <;> rw [Tree.isNode_seed] <;>
    rintro ⟨k, hk, h⟩
  · have := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil,
      List.length_replicate] at this hk
    omega
  · have : true ∈ List.replicate k false := h ▸ by simp
    simp at this

/-- The nodes of the initial chain for a one-element list are closed under prefixes. -/
theorem seed_singleton_prefix_closed (F : Formula ℕ) :
    ∀ p q, (Tree.seed [F]).IsNode p → q <+: p → (Tree.seed [F]).IsNode q :=
  ((propositionalTableau ℕ).shape_of_reflTransGen .refl).2.1

/-- The tableau for `{P ∨ Q}` after one beta step at the end of the initial chain. -/
abbrev orTableau : Tree ℕ := (Tree.seed [P.or Q]).graft [false] (P.or Q) (.beta P Q)

theorem orTableau_isTableau : (propositionalTableau ℕ).IsTableau {P.or Q} orTableau :=
  ⟨[P.or Q], List.nodup_singleton _, by simp,
    .single ⟨[false], P.or Q, .beta P Q, isLeaf_seed_singleton _,
      ⟨[false], List.prefix_refl _, 0, rfl, rfl⟩,
      (propositionalTableau_rule_eq_some_iff _ _).mpr (.inr (.inl rfl)), rfl⟩⟩

/-- The valuation making `P` false and `Q` true. -/
def v₀ : ℕ → Bool := fun n => n == 1

/-- It satisfies `P ∨ Q`. -/
example : ∀ F ∈ ({P.or Q} : Set (Formula ℕ)), F.evalBool v₀ = true := by
  simp [v₀]

/-- It satisfies the formulas on the path to `[false, true]`, which carries `Q`. -/
theorem orTableau_right :
    orTableau.IsBranch {q | q <+: [false, true]} ∧
      ∀ F, orTableau.HasOn {q | q <+: [false, true]} F → F.evalBool v₀ = true := by
  obtain ⟨hleaf, hon⟩ := Tree.graft_beta_leaf_true (seed_singleton_prefix_closed _)
    (isLeaf_seed_singleton (P.or Q)) (P.or Q) P Q
  refine ⟨.inl ⟨_, hleaf, rfl⟩, fun F hF => ?_⟩
  rcases hon F hF with ⟨q, hq, i, -, hi⟩ | rfl
  · rcases i with _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp [v₀]
    · simp at hi
  · simp [v₀]

/-- It does not satisfy the formulas on the path to `[false, false]`, which carries `P`. -/
example : orTableau.IsBranch {q | q <+: [false, false]} ∧
    orTableau.HasOn {q | q <+: [false, false]} P ∧ P.evalBool v₀ = false := by
  obtain ⟨hleaf, -⟩ := Tree.graft_beta_leaf_false (seed_singleton_prefix_closed _)
    (isLeaf_seed_singleton (P.or Q)) (P.or Q) P Q
  refine ⟨.inl ⟨_, hleaf, rfl⟩, ⟨[false, false], List.prefix_refl _, ?_⟩, by simp [v₀]⟩
  simp

/-- From the satisfiable path, the theorem recovers a satisfying valuation of `{P ∨ Q}`. -/
example : ∃ v : ℕ → Bool, ∀ F ∈ ({P.or Q} : Set (Formula ℕ)), F.evalBool v = true :=
  (satisfiable_iff_exists_branch_satisfiable orTableau_isTableau).mpr
    ⟨_, orTableau_right.1, v₀, orTableau_right.2⟩

/-! ### An alpha step closing the tableau -/

/-- The tableau for `{P ∧ ¬P}` after one alpha step at the end of the initial chain. -/
abbrev andTableau : Tree ℕ := (Tree.seed [P.and P.neg]).graft [false] (P.and P.neg) (.alpha P P.neg)

theorem andTableau_isTableau : (propositionalTableau ℕ).IsTableau {P.and P.neg} andTableau :=
  ⟨[P.and P.neg], List.nodup_singleton _, by simp,
    .single ⟨[false], P.and P.neg, .alpha P P.neg, isLeaf_seed_singleton _,
      ⟨[false], List.prefix_refl _, 0, rfl, rfl⟩,
      (propositionalTableau_rule_eq_some_iff _ _).mpr (.inl rfl), rfl⟩⟩

/-- `[false, false, false]` is a leaf, and `P` and `¬P` lie on the path to it. -/
theorem andTableau_leaf : andTableau.IsLeaf [false, false, false] ∧
    andTableau.HasOn {q | q <+: [false, false, false]} P ∧
      andTableau.HasOn {q | q <+: [false, false, false]} P.neg := by
  obtain ⟨hleaf, -⟩ := Tree.graft_alpha_leaf (seed_singleton_prefix_closed _)
    (isLeaf_seed_singleton (P.and P.neg)) (P.and P.neg) P P.neg
  exact ⟨hleaf, ⟨[false, false], by simp, by simp⟩, ⟨[false, false, false], by simp, by simp⟩⟩

/-- So no valuation satisfies the formulas on that branch, and none satisfies `{P ∧ ¬P}`. -/
example : (¬ ∃ v : ℕ → Bool, ∀ F, andTableau.HasOn {q | q <+: [false, false, false]} F →
      F.evalBool v = true) ∧
    ¬ ∃ v : ℕ → Bool, ∀ F ∈ ({P.and P.neg} : Set (Formula ℕ)), F.evalBool v = true := by
  refine ⟨fun ⟨v, hv⟩ => ?_, fun ⟨v, hv⟩ => ?_⟩
  · have h1 := hv P andTableau_leaf.2.1
    have h2 := hv P.neg andTableau_leaf.2.2
    simp_all
  · have := hv _ rfl
    simp at this

#print axioms satisfiable_iff_exists_branch_satisfiable

/-- A satisfiable set, here `{p₀}` for an atom `p₀`, has no closed finite tableau. -/
example : ¬ ∃ T : Tree ℕ,
    (propositionalTableau ℕ).IsTableau {Formula.atom 0} T ∧ T.Closed := fun ⟨_, hT, hc⟩ =>
  tableau_soundness.1 hT hc ⟨fun _ => true, by simp⟩

/-- A tableau proof of `p₀ ∨ ¬p₀` would make it true under every valuation, as it is. -/
example (T : Tree ℕ)
    (hT : (propositionalTableau ℕ).IsProof ((Formula.atom 0).or (Formula.atom 0).neg) T)
    (v : ℕ → Bool) : ((Formula.atom 0).or (Formula.atom 0).neg).evalBool v = true :=
  tableau_soundness.2 hT v

/-- An atom has no tableau proof: it is false under the valuation that is `false` everywhere. -/
example : ¬ ∃ T : Tree ℕ, (propositionalTableau ℕ).IsProof (Formula.atom 0) T :=
  fun ⟨_, hT⟩ => by simpa using tableau_soundness.2 hT (fun _ => false)

#print axioms tableau_soundness

end CSLibExtTest.Logics.Propositional.TableauSatisfiabilityTests
