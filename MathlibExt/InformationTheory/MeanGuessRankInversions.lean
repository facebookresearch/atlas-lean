/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **Excess mean guessing rank is the sum of probability gaps over inverted pairs.**
Sort finitely many symbols by nonincreasing mass, indexing ranks from zero. Any alternative
order incurs exactly one charge $p_i-p_j$ for each pair $i<j$ that it reverses. Thus the
minimum expected rank is achieved by the sorted order, and the other optimizers are exactly
those orders that reverse only ties. With normalized masses the same excess holds if the
first guess is counted as one rather than zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §10.1, Theorem 10.2, pp. 198–199, ranks symbols by mass to assign
lossless codewords of increasing length. The exact rank-cost decomposition and equality
criterion for guessing orders are derived here; rank is not binary codeword length.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem mean_guess_rank_inversions {n : ℕ} (p : Fin n → ℝ) (hp : Antitone p) :
    let cost := fun r : Equiv.Perm (Fin n) => ∑ i, p i * ((r i).val : ℝ)
    let idCost := ∑ i, p i * (i.val : ℝ)
    ∀ r : Equiv.Perm (Fin n),
      cost r = idCost + (∑ i, ∑ j, if i < j ∧ r j < r i then p i - p j else 0) ∧
      idCost ≤ cost r ∧ (cost r = idCost ↔ ∀ i j, i < j → r j < r i → p i = p j) := by
  classical
  intro cost idCost r
  let atom := fun (s : Equiv.Perm (Fin n)) (i j : Fin n) => if s j < s i then p i else 0
  have counts (s : Equiv.Perm (Fin n)) (i : Fin n) : ∑ j, atom s i j = p i * ((s i).val : ℝ) := by
    have e := Equiv.sum_comp s (fun j => if j < s i then p i else 0)
    change (∑ j, if s j < s i then p i else 0) = _; rw [e, ←sum_filter]
    have f : (univ.filter fun j : Fin n => j < s i) = Iio (s i) := by ext; simp
    simp [f,Fin.card_Iio,nsmul_eq_mul,mul_comm]
  let inv := fun i j : Fin n => if i < j ∧ r j < r i then p i - p j else 0
  let idp : Equiv.Perm (Fin n) := Equiv.refl _
  have pair (i j : Fin n) : atom r i j + atom r j i =
      (atom idp i j + atom idp j i) + (inv i j + inv j i) := by
    dsimp only [atom,idp,Equiv.refl_apply,inv]
    rcases lt_trichotomy i j with h|h|h
    · rcases lt_or_gt_of_ne (r.injective.ne h.ne) with e|e <;>
        simp [h,h.not_gt,e,e.not_gt]
    · subst j; simp
    · rcases lt_or_gt_of_ne (r.injective.ne h.ne) with e|e <;>
        simp [h,h.not_gt,e,e.not_gt]
  have twice (f : Fin n → Fin n → ℝ) :
      (∑ i, ∑ j, (f i j + f j i)) = 2 * ∑ i, ∑ j, f i j := by
    simp only [sum_add_distrib]; rw [sum_comm (f := fun i j => f j i)]; ring
  have sumid (s : Equiv.Perm (Fin n)) : ∑ i, ∑ j, atom s i j = cost s := by simp_rw [counts]; rfl
  have total := congrArg (fun f : Fin n → Fin n → ℝ => ∑ i, ∑ j, f i j)
    (funext fun i => funext fun j => pair i j)
  change (∑ i, ∑ j, (atom r i j + atom r j i)) =
    ∑ i, ∑ j, ((atom idp i j + atom idp j i) + (inv i j + inv j i)) at total
  have rhs : (∑ i, ∑ j, ((atom idp i j + atom idp j i) + (inv i j + inv j i))) =
      2 * cost idp + 2 * ∑ i, ∑ j, inv i j := by
    simp_rw [sum_add_distrib]; simp_rw [sumid]
    rw [sum_comm (f := fun i j => atom idp j i),sum_comm (f := fun i j => inv j i),sumid]; ring
  rw [twice,sumid,rhs] at total
  have idEq : cost idp = idCost := rfl
  have exactCost : cost r = idCost + ∑ i, ∑ j, inv i j := by linarith only [total,idEq]
  have nn i j : 0 ≤ inv i j := by
    dsimp only [inv]; split_ifs with h
    · exact sub_nonneg.mpr (hp h.1.le)
    · rfl
  have rows i : 0 ≤ ∑ j, inv i j := sum_nonneg fun j _ => nn i j
  refine ⟨exactCost, by linarith only [exactCost,sum_nonneg (s := univ) (fun i _ => rows i)], ?_⟩
  constructor
  · intro eq i j h e
    have z : ∑ i, ∑ j, inv i j = 0 := by linarith only [eq,exactCost]
    have row := (sum_eq_zero_iff_of_nonneg (fun i _ => rows i)).mp z i (mem_univ _)
    have cell := (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp row j (mem_univ _)
    change (if i < j ∧ r j < r i then p i - p j else 0) = 0 at cell
    rw [ite_eq_left (show i < j ∧ r j < r i from ⟨h,e⟩)] at cell
    exact sub_eq_zero.mp cell
  · intro h
    have z i j : inv i j = 0 := by
      dsimp only [inv]; split_ifs with e
      · rw [h i j e.1 e.2,sub_self]
      · rfl
    simpa [z] using exactCost

end InformationTheory
