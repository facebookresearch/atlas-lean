/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.DuplicationHistory
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Invariant statistics of compatible duplication histories

A complementarity event records an original edge across the child clades of an internal node.
Each common neighbor accounts for one additional edge removed by the backward graph merge.
Neither assertion presupposes that contraction orders differ only by a permutation of labels.
See Li, Choi, Wu and Zhang, arXiv:1203.2430v1, §2.6 and Appendix.
-/

@[expose] public section
namespace Domains.Biology.ComputationalBiology.DMC

variable {V : Type*}

/-- Complementarity: one precisely when the two current siblings are adjacent. -/
noncomputable def Cherry.delta (G : SimpleGraph V) (c : Cherry V) : ℕ := by
  classical exact if Cross G c.left c.right then 1 else 0

/-- Extension: the number of outsiders adjacent to both siblings. -/
noncomputable def Cherry.alpha (G : SimpleGraph V) (c : Cherry V) : ℕ := by
  classical exact (c.others.filter (fun t => decide (Cross G c.left t ∧ Cross G c.right t))).length

/-- Loss: the number of outsiders adjacent to precisely one sibling, not counting the siblings. -/
noncomputable def Cherry.beta (G : SimpleGraph V) (c : Cherry V) : ℕ := by
  classical
  exact (c.others.filter (fun t => decide (¬ (Cross G c.left t ↔ Cross G c.right t)))).length

/-- Sum one contribution at each internal node of a labelled full binary tree. -/
def internalSum (w : FreeMagma V → FreeMagma V → ℕ) : FreeMagma V → ℕ
  | .of _ => 0
  | .mul a b => internalSum w a + internalSum w b + w a b

/-- Each internal node contributes exactly once along a complete run. The weight can distinguish
any chosen pair of children, independently of their surviving labels and contraction time. -/
theorem Run.sum_internal {vs : List V} {s : List (Live V)} (h : Run vs s)
    (w : FreeMagma V → FreeMagma V → ℕ) :
    (h.steps.map (fun c => w c.left c.right)).sum =
      ((s.map Live.tree).map (internalSum w)).sum := by
  induction h with
  | start => simp [Run.steps, List.map_map, Function.comp_def, Live.singleton, internalSum]
  | reorder _ p ih => exact ih.trans (((p.map _).map _).sum_eq)
  | join prior a b p k ih =>
    have q := ((p.map Live.tree).map (internalSum w)).sum_eq
    simp only [List.map_cons, List.sum_cons] at q
    simp only [Run.steps, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, ih, q, Live.join, internalSum]
    omega

private noncomputable def bit (G : SimpleGraph V) (a b : FreeMagma V) : ℕ := by
  classical exact if Cross G a b then 1 else 0

/-- Count the unordered adjacent pairs of distinct frontier positions. -/
noncomputable def edges (G : SimpleGraph V) : List (FreeMagma V) → ℕ
  | [] => 0
  | a :: r => (r.map (fun b => by classical exact if Cross G a b then 1 else 0)).sum + edges G r

private theorem edges_perm (G : SimpleGraph V) {s t : List (FreeMagma V)} (p : s.Perm t) :
    edges G s = edges G t := by
  classical
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg₂ (· + ·) ((p.map _).sum_eq) ih
  | swap a b r =>
    simp only [edges, List.map_cons, List.sum_cons, cross_comm G b a]
    omega
  | trans _ _ h k => exact h.trans k

/-- A backward merge removes the sibling edge if present, and one edge per common neighbor. -/
theorem edges_cherry (G : SimpleGraph V) (a b : FreeMagma V) (r : List (FreeMagma V)) :
    edges G (a :: b :: r) = edges G (a * b :: r) +
      (Cherry.mk a b r).delta G + (Cherry.mk a b r).alpha G := by
  classical
  have count : (r.map (bit G a)).sum + (r.map (bit G b)).sum =
      (r.map (bit G (a * b))).sum + (Cherry.mk a b r).alpha G := by
    induction r with
    | nil => simp [Cherry.alpha]
    | cons t r ih =>
      simp only [Cherry.alpha] at ih ⊢
      by_cases h : Cross G a t <;> by_cases k : Cross G b t <;>
        simp [bit, cross_join, h, k] at ih ⊢ <;> omega
  change bit G a b + (r.map (bit G a)).sum + ((r.map (bit G b)).sum + edges G r) =
    (r.map (bit G (a * b))).sum + edges G r + bit G a b + _
  omega

/-- Telescoping the actual edge changes leaves the complementarity and extension totals. -/
theorem Run.edge_accounting (G : SimpleGraph V) {vs : List V} {s : List (Live V)} (h : Run vs s) :
    edges G (vs.map FreeMagma.of) = edges G (s.map Live.tree) +
      (h.steps.map (Cherry.delta G)).sum + (h.steps.map (Cherry.alpha G)).sum := by
  induction h with
  | start => simp [Run.steps, List.map_map, Function.comp_def, Live.singleton]
  | reorder _ p ih => simpa only [Run.steps, ← edges_perm G (p.map Live.tree)] using ih
  | join prior a b p k ih =>
    have q := edges_perm G (p.map Live.tree)
    simp only [List.map_cons, edges_cherry] at q
    simp only [Run.steps, List.map_cons, List.map_append, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, Live.join]
    omega

/-- Complementarity, extension and length are invariants of the fixed graph and forest. -/
theorem History.invariants (G : SimpleGraph V) {obs : Observation V} {forest : List (FreeMagma V)}
    (h k : History obs forest) :
    (h.run.steps.map (Cherry.delta G)).sum = (k.run.steps.map (Cherry.delta G)).sum ∧
    (h.run.steps.map (Cherry.alpha G)).sum = (k.run.steps.map (Cherry.alpha G)).sum ∧
    h.run.steps.length = k.run.steps.length := by
  classical
  have total (w : FreeMagma V → FreeMagma V → ℕ) :=
    (h.run.sum_internal w).trans ((by rw [h.roots, k.roots] :
        ((h.final.map Live.tree).map (internalSum w)).sum =
          ((k.final.map Live.tree).map (internalSum w)).sum).trans (k.run.sum_internal w).symm)
  have hd := total (bit G)
  change (h.run.steps.map (Cherry.delta G)).sum = (k.run.steps.map (Cherry.delta G)).sum at hd
  have a := h.run.edge_accounting G
  have b := k.run.edge_accounting G
  rw [h.roots] at a
  rw [k.roots] at b
  refine ⟨hd, by omega, ?_⟩
  simpa using total (fun _ _ => 1)

/-- The frontier edge potential is the cardinality of Mathlib's undirected edge set. -/
theorem edges_eq_card (G : SimpleGraph V) (s : List (FreeMagma V)) :
    edges G s = by classical exact (frontierGraph G s.get).edgeFinset.card := by
  classical
  have oriented (t : List (FreeMagma V)) := (frontierGraph G t.get).two_mul_card_edgeFinset
  simp only [Finset.card_filter, Fintype.sum_prod_type] at oriented
  have twice : 2 * edges G s = ∑ i : Fin s.length, ∑ j : Fin s.length,
      if i ≠ j ∧ Cross G (s.get i) (s.get j) then 1 else 0 := by
    induction s with
    | nil => simp [edges]
    | cons a r ih =>
      have row : (r.map (bit G a)).sum = ∑ j : Fin r.length, bit G a (r.get j) := by
        rw [← List.sum_ofFn, ← List.ofFn_get r]
        simp
      simp only [List.length_cons, Fin.sum_univ_succ, ne_eq, not_true_eq_false, false_and,
        ↓reduceIte, (Fin.succ_ne_zero _).symm, Fin.succ_ne_zero, not_false_eq_true, true_and,
        Fin.succ_inj, List.get_eq_getElem, Fin.val_succ, Fin.val_zero,
        List.getElem_cons_succ, List.getElem_cons_zero, Nat.zero_add, Finset.sum_add_distrib]
      change 2 * ((r.map (bit G a)).sum + edges G r) = _
      simp only [List.get_eq_getElem] at row ih
      rw [Nat.mul_add, ih, row]
      simp only [bit, cross_comm G _ a]
      rw [two_mul, add_assoc, add_right_inj, add_comm]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [twice, oriented]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (frontierGraph G s.get).Adj i j
  · rw [ite_eq_left h, ite_eq_left (show i ≠ j ∧ Cross G (s.get i) (s.get j) from h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ (i ≠ j ∧ Cross G (s.get i) (s.get j)) from h)]

end Domains.Biology.ComputationalBiology.DMC
