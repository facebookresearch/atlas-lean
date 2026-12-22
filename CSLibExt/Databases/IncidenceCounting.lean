/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.PositivePartitionedCNF
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

/-!
# Recovering independent-set counts from positive partitioned 2-CNF

A graph on `n` labelled vertices is given by two endpoint maps from `m` edge labels.
Put the original vertices on the left and `k` copies of each edge on the right.
Fix the left assignment. A right variable is free precisely when both endpoints
of its edge are true, so the count evaluates a polynomial in `2 ^ k`. Taking
`k > n` makes its constant coefficient recoverable by one remainder operation.

This is a counting identity for the existing framed encoding. It does not assume
or assert any running-time bound or complexity-class completeness result.
-/

@[expose] public section

namespace Cslib.Databases.PositivePartitionedCNF

open Finset

variable {n m : ℕ} (u v : Fin m → Fin n) (k : ℕ)

/-- Bipartite incidence matrix with `k` right vertices per labelled edge. A column
indexed by `(e,j)` is incident with `u e` and `v e`. Repeated edges, loops and isolated
vertices are allowed; the ordering of the copies uses `finProdFinEquiv`. -/
def clonedIncidence (i : Fin n) (c : Fin (m * k)) : Bool :=
  let e := (finProdFinEquiv.symm c).1
  decide (i = u e ∨ i = v e)

private abbrev Free (a : Fin n → Bool) := {e : Fin m // a (u e) = true ∧ a (v e) = true}

private def extend (a : Fin n → Bool) (f : Free u v a → Fin k → Bool) :
    Fin n ⊕ Fin (m * k) → Bool :=
  Sum.elim a fun c =>
    let p : Fin m × Fin k := finProdFinEquiv.symm c
    if h : a (u p.1) = true ∧ a (v p.1) = true then f ⟨p.1, h⟩ p.2 else true

private lemma extend_sat (a : Fin n → Bool) (f : Free u v a → Fin k → Bool) :
    Satisfies (clonedIncidence u v k) (extend u v k a f) := by
  intro i c
  obtain ⟨⟨e, j⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp only [clonedIncidence, Equiv.symm_apply_apply, decide_eq_true_eq, extend,
    Sum.elim_inl, Sum.elim_inr]
  intro hi
  split
  · rename_i h
    rcases hi with rfl | rfl
    · exact Or.inl h.1
    · exact Or.inl h.2
  · exact Or.inr rfl

private lemma forced {w : Fin n ⊕ Fin (m * k) → Bool}
    (hw : Satisfies (clonedIncidence u v k) w) (e : Fin m) (j : Fin k)
    (h : ¬(w (.inl (u e)) = true ∧ w (.inl (v e)) = true)) :
    w (.inr (finProdFinEquiv (e, j))) = true := by
  by_contra no
  apply h
  constructor
  · exact (hw (u e) (finProdFinEquiv (e, j)) (by simp [clonedIncidence])).resolve_right no
  · exact (hw (v e) (finProdFinEquiv (e, j)) (by simp [clonedIncidence])).resolve_right no

private def choices :
    (Σ a : Fin n → Bool, Free u v a → Fin k → Bool) ≃
      {w // Satisfies (clonedIncidence u v k) w} where
  toFun p := ⟨extend u v k p.1 p.2, extend_sat u v k p.1 p.2⟩
  invFun w := ⟨fun i => w.1 (.inl i), fun e j => w.1 (.inr (finProdFinEquiv (e.1, j)))⟩
  left_inv := by
    rintro ⟨a, f⟩
    refine congrArg (Sigma.mk a) ?_
    funext e j
    change extend u v k a f (.inr (finProdFinEquiv (e.1, j))) = f e j
    simp only [extend, Sum.elim_inr, Equiv.symm_apply_apply]
    split
    · rfl
    · rename_i h; exact (h e.2).elim
  right_inv := by
    rintro ⟨w, hw⟩
    apply Subtype.ext
    funext i
    cases i with
    | inl i => rfl
    | inr c =>
      obtain ⟨⟨e, j⟩, rfl⟩ := finProdFinEquiv.surjective c
      simp only [extend, Sum.elim_inr, Equiv.symm_apply_apply]
      split
      · rfl
      · rename_i h
        exact (forced u v k hw e j h).symm

/-- For any number `k` of edge copies, the model count is the sum over vertex subsets
of `(2 ^ k) ^ d`, where `d` counts the edge labels with both endpoints in the subset.
A Boolean function represents a subset by its true entries. -/
theorem count_clonedIncidence :
    count (clonedIncidence u v k) = ∑ a : Fin n → Bool,
      (2 ^ k) ^ #{e : Fin m | a (u e) = true ∧ a (v e) = true} := by
  unfold count
  rw [← Fintype.card_subtype, ← Fintype.card_congr (choices u v k), Fintype.card_sigma]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact congrArg (fun d : ℕ => (2 ^ k) ^ d)
    (Fintype.card_subtype (fun e : Fin m => a (u e) = true ∧ a (v e) = true))

/-- One call to the framed positive partitioned 2-CNF count recovers the number of
independent vertex subsets of the graph given by `u` and `v`. Use `k > n` copies of
each edge and reduce the answer modulo `2 ^ k`. The result counts isolated vertices
as free choices, and a loop excludes its endpoint. No simplicity assumption is needed. -/
theorem countEncoded_incidence_mod (hk : n < k) :
    countEncoded (encode (clonedIncidence u v k)) % (2 ^ k) =
      #{a : Fin n → Bool | ∀ e : Fin m, ¬(a (u e) = true ∧ a (v e) = true)} := by
  let P := fun a : Fin n → Bool => ∀ e : Fin m, ¬(a (u e) = true ∧ a (v e) = true)
  let d := fun a : Fin n → Bool => #{e : Fin m | a (u e) = true ∧ a (v e) = true}
  have bound : #(univ.filter P) < 2 ^ k := by
    refine (card_filter_le _ _).trans_lt ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by decide) hk
  have term (a : Fin n → Bool) : (2 ^ k) ^ d a % (2 ^ k) = if P a then 1 else 0 := by
    split
    · rename_i h
      have z : d a = 0 := by
        apply card_eq_zero.mpr
        exact eq_empty_iff_forall_notMem.mpr fun e he => h e (mem_filter.mp he).2
      rw [z, pow_zero, Nat.mod_eq_of_lt]
      simpa only [pow_zero] using Nat.pow_lt_pow_right (by decide : 1 < 2)
        (Nat.zero_le n |>.trans_lt hk)
    · rename_i h
      have p : 0 < d a := by
        apply card_pos.mpr
        obtain ⟨e, he⟩ := not_forall.mp h
        exact ⟨e, mem_filter.mpr ⟨mem_univ _, not_not.mp he⟩⟩
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self _ p.ne')
  rw [countEncoded_encode, count_clonedIncidence, sum_nat_mod]
  have e := sum_congr (s₁ := univ) rfl (fun a _ => term a)
  rw [e, sum_boole, Nat.cast_id, Nat.mod_eq_of_lt bound]

end Cslib.Databases.PositivePartitionedCNF
