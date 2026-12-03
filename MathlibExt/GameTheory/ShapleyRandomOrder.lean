/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyValueFormula
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Logic.Equiv.Option
import Mathlib.Order.Interval.Finset.Fin

/-! # The random-order formula for the Shapley value

For a real-valued cooperative game on a finite player type with decidable equality, the
subset-weight Shapley value of any player is its average marginal contribution over all orders.
The game is normalized at the empty coalition; no monotonicity or submodularity is needed.
We count orders by their predecessor coalition: once that coalition is fixed, the players on
its side of the specified player and the players on the other side can be ordered independently.

## References

* Kamal Jain and Mohammad Mahdian, “Cost Sharing,” in *Algorithmic Game Theory*, Cambridge
  University Press, 2007, pp. 385–410, §15.6.1, p. 403 (both formulas and the count).
* Éva Tardos and Vijay V. Vazirani, “Basic Solution Concepts and Computational Issues,” in
  *Algorithmic Game Theory*, Cambridge University Press, 2007, pp. 3–28, Example 1.14, p. 22
  (random-order formula).
-/

namespace MathlibExt.GameTheory.ShapleyValue

open Finset

variable {Player : Type*} [Fintype Player]

private abbrev Order (Player : Type*) [Fintype Player] := Fin (Fintype.card Player) ≃ Player

private def predecessors (i : Player) (e : Order Player) : Finset Player :=
  univ.filter fun j => e.symm j < e.symm i

private theorem mem_predecessors (i j : Player) (e : Order Player) :
    j ∈ predecessors i e ↔ e.symm j < e.symm i := by
  simp [predecessors]

private theorem card_predecessors (i : Player) (e : Order Player) :
    (predecessors i e).card = (e.symm i).val := by
  have E : ↥(predecessors i e) ≃ ↥(Iio (e.symm i)) :=
    e.symm.subtypeEquiv fun j => (mem_predecessors i j e).trans mem_Iio.symm
  simpa only [Fintype.card_coe, Fin.card_Iio] using Fintype.card_congr E

/-- Restrict a partition-preserving equivalence to each of the two parts. -/
private def partitionEquiv {α β : Type*} (p : α → Prop) (q : β → Prop)
    [DecidablePred p] [DecidablePred q] :
    {e : α ≃ β // ∀ a, p a ↔ q (e a)} ≃
      ({a // p a} ≃ {b // q b}) × ({a // ¬p a} ≃ {b // ¬q b}) where
  toFun e := (e.val.subtypeEquiv e.prop, e.val.subtypeEquiv fun a => not_congr (e.prop a))
  invFun ef := ⟨(Equiv.sumCompl p).symm.trans ((ef.1.sumCongr ef.2).trans (Equiv.sumCompl q)),
    fun a => by
      by_cases h : p a
      · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos h,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
        exact iff_of_true h (ef.1 ⟨a, h⟩).prop
      · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg h,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
        exact iff_of_false h (ef.2 ⟨a, h⟩).prop⟩
  left_inv e := by
    apply Subtype.ext
    ext a
    by_cases h : p a <;> simp [h, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
  right_inv ef := by
    apply Prod.ext <;> ext a <;>
      simp [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]

variable [DecidableEq Player]

-- The rank of `i` is forced by the size of `S`. Remove that rank and `i`, then split the
-- remaining positions and players into their predecessor and successor blocks.
private theorem card_orders_with_predecessors (i : Player) (S : Finset Player) (hi : i ∉ S) :
    Fintype.card {e : Order Player // predecessors i e = S} =
      S.card.factorial * (Fintype.card Player - 1 - S.card).factorial := by
  classical
  have hS : S.card < Fintype.card Player := by
    simpa only [Fintype.card_coe] using Fintype.card_subtype_lt (p := fun j : Player => j ∈ S) hi
  let k : Fin (Fintype.card Player) := ⟨S.card, hS⟩
  let d := Equiv.optionSubtypeNe k
  let p : {r : Fin (Fintype.card Player) // r ≠ k} → Prop := fun r => r.val < k
  let q : {j : Player // j ≠ i} → Prop := fun j => j.val ∈ S
  let e₁ : {e : Order Player // predecessors i e = S} ≃
      {e : Option {r : Fin (Fintype.card Player) // r ≠ k} ≃ Player //
        e none = i ∧ ∀ r, p r ↔ e (some r) ∈ S} := by
    apply Equiv.subtypeEquiv (Equiv.equivCongr d.symm (Equiv.refl Player))
    intro e
    change predecessors i e = S ↔ e (d none) = i ∧ ∀ r, p r ↔ e (d (some r)) ∈ S
    simp only [d, Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some]
    constructor
    · intro h
      have hk : e.symm i = k := Fin.ext (by rw [← card_predecessors i e, h])
      refine ⟨(e.eq_symm_apply).mp hk.symm, fun r => ?_⟩
      rw [← h, mem_predecessors, e.symm_apply_apply, hk]
    · rintro ⟨hk, h⟩
      have hk' : e.symm i = k := (e.symm_apply_eq).mpr hk.symm
      ext j
      rw [mem_predecessors, hk']
      by_cases hj : e.symm j = k
      · have : j = i := by rw [← e.apply_symm_apply j, hj, hk]
        subst j
        simp [hk', hi]
      · simpa [p] using h ⟨e.symm j, hj⟩
  let e₂ : {e : Option {r : Fin (Fintype.card Player) // r ≠ k} ≃ Player //
        e none = i ∧ ∀ r, p r ↔ e (some r) ∈ S} ≃
      {e : {r : Fin (Fintype.card Player) // r ≠ k} ≃ {j : Player // j ≠ i} //
        ∀ r, p r ↔ q (e r)} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun e : Option {r : Fin (Fintype.card Player) // r ≠ k} ≃ Player => e none = i)
      (fun e => ∀ r, p r ↔ e (some r) ∈ S)).symm.trans
      ((Equiv.optionSubtype i).subtypeEquiv fun _ => by simp [q])
  let left : {r // p r} ≃ ↥(Iio k) :=
    ⟨fun r => ⟨r.val.val, mem_Iio.mpr r.prop⟩,
      fun r => ⟨⟨r.val, (mem_Iio.mp r.prop).ne⟩, mem_Iio.mp r.prop⟩,
      fun _ => rfl, fun _ => rfl⟩
  let right : {r // ¬p r} ≃ ↥(Ioi k) :=
    ⟨fun r => ⟨r.val.val, mem_Ioi.mpr (lt_of_le_of_ne (le_of_not_gt r.prop) r.val.prop.symm)⟩,
      fun r => ⟨⟨r.val, (mem_Ioi.mp r.prop).ne'⟩, not_lt_of_gt (mem_Ioi.mp r.prop)⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hleft : Fintype.card {r // p r} = S.card := by
    simpa only [Fintype.card_coe, Fin.card_Iio] using Fintype.card_congr left
  have hright : Fintype.card {r // ¬p r} = Fintype.card Player - 1 - S.card := by
    simpa only [Fintype.card_coe, Fin.card_Ioi] using Fintype.card_congr right
  have hleft' : Fintype.card {j // q j} = S.card := by
    let E : {j // q j} ≃ ↥S :=
      ⟨fun j => ⟨j.val.val, j.prop⟩, fun j => ⟨⟨j.val, ne_of_mem_of_not_mem j.prop hi⟩, j.prop⟩,
        fun _ => rfl, fun _ => rfl⟩
    simpa only [Fintype.card_coe] using Fintype.card_congr E
  have hright' : Fintype.card {j // ¬q j} = Fintype.card Player - 1 - S.card := by
    rw [Fintype.card_subtype_compl q, hleft', Fintype.card_subtype_compl (· = i),
      Fintype.card_subtype_eq]
  rw [Fintype.card_congr (e₁.trans (e₂.trans (partitionEquiv p q))), Fintype.card_prod,
    Fintype.card_equiv (Fintype.equivOfCardEq (hleft.trans hleft'.symm)),
    Fintype.card_equiv (Fintype.equivOfCardEq (hright.trans hright'.symm)), hleft, hright]

-- Use the public telescoping identity to recover the weights in the valid range.
private theorem weight_mul_factorial {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    shapleyWeight n s * (n.factorial : ℝ) = (s - 1).factorial * ((n - s).factorial : ℝ) := by
  have mul_pred (m : ℕ) (hm : m ≠ 0) :
      (m : ℝ) * ((m - 1).factorial : ℝ) = (m.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred hm
  have hn : 1 ≤ n := hs.trans hsn
  induction hsn using Nat.decreasingInduction with
  | self =>
    have hw : (n : ℝ) * shapleyWeight n n = 1 := by
      simpa using shapleyWeight_telescope hn (Nat.le_refl n)
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))
    simp [← mul_assoc, hw, mul_pred n (by omega)]
  | of_succ s hsn ih =>
    have hw : (s : ℝ) * shapleyWeight n s = ((n - s : ℕ) : ℝ) * shapleyWeight n (s + 1) := by
      exact sub_eq_zero.mp ((shapleyWeight_telescope hs hsn.le).trans (ite_eq_right hsn.ne))
    have hpred : n - s - 1 = n - (s + 1) := by omega
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : s ≠ 0))
    calc
      (s : ℝ) * (shapleyWeight n s * (n.factorial : ℝ)) =
          ((n - s : ℕ) : ℝ) * (shapleyWeight n (s + 1) * (n.factorial : ℝ)) := by
        rw [← mul_assoc, hw, mul_assoc]
      _ = (s : ℝ) * ((s - 1).factorial * ((n - s).factorial : ℝ)) := by
        rw [ih (by omega), Nat.add_sub_cancel, ← hpred, ← mul_pred (n - s) (by omega),
          ← mul_pred s (by omega)]
        ring

/-- **Subset-weight and random-order formulas for the Shapley value agree.** For a normalized
real-valued game `v` on `n` players and any player `i`, the subset-weight sum `shapleyFormula v i`
is the sum of `v(P ∪ {i}) - v(P)` over all enumerations `e : Fin n ≃ Player`, divided by `n!`.
Here `P` consists of the players whose position under `e` is strictly before `i`'s. The existing
subset formula uses `T = P ∪ {i}` as its index, so the weight is
`(|T| - 1)! (n - |T|)! / n! = |P|! (n - 1 - |P|)! / n!`. The empty coalition has cost zero
in `CoopGame`; subtracting a constant `c(∅)` from every cost leaves both marginal formulas
unchanged. There is no player to evaluate on an empty player type, and `n!` is never zero.

See Kamal Jain and Mohammad Mahdian, “Cost Sharing,” §15.6.1, p. 403, and Éva Tardos and
Vijay V. Vazirani, “Basic Solution Concepts and Computational Issues,” Example 1.14, p. 22,
in *Algorithmic Game Theory* (2007). -/
public theorem shapleyFormula_eq_average_marginal (v : CoopGame Player) (i : Player) :
    shapleyFormula v i =
      (∑ e : Fin (Fintype.card Player) ≃ Player,
        let P := univ.filter fun j => e.symm j < e.symm i
        v.charFun ↑(insert i P) - v.charFun ↑P) / (Fintype.card Player).factorial := by
  classical
  let coalition (e : Order Player) := insert i (predecessors i e)
  let marginal (T : Finset Player) := v.charFun ↑T - v.charFun ↑(T.erase i)
  have hnot (e : Order Player) : i ∉ predecessors i e := by simp [mem_predecessors]
  have hcoal (e : Order Player) : coalition e ∈ univ.filter (fun T => i ∈ T) := by
    simp [coalition]
  have hm : (∑ e : Order Player,
      let P := univ.filter fun j => e.symm j < e.symm i
      v.charFun ↑(insert i P) - v.charFun ↑P) = ∑ e : Order Player, marginal (coalition e) := by
    refine sum_congr rfl fun e _ => ?_
    simp [marginal, coalition, predecessors]
  rw [hm, shapleyFormula_apply, ← sum_fiberwise_of_maps_to' (fun e _ => hcoal e), sum_div]
  refine sum_congr rfl fun T hT => ?_
  have hi : i ∈ T := (mem_filter.mp hT).2
  have hfiber (e : Order Player) : coalition e = T ↔ predecessors i e = T.erase i := by
    constructor
    · intro h
      simpa only [coalition, erase_insert (hnot e)] using congrArg (·.erase i) h
    · intro h
      change insert i (predecessors i e) = T
      rw [h, insert_erase hi]
  have hc : (univ.filter fun e : Order Player => coalition e = T).card =
      (T.card - 1).factorial * (Fintype.card Player - T.card).factorial := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquivRight hfiber),
      card_orders_with_predecessors i (T.erase i) (notMem_erase _ _), card_erase_of_mem hi,
      show Fintype.card Player - 1 - (T.card - 1) = Fintype.card Player - T.card by
        have := card_pos.mpr ⟨i, hi⟩
        omega]
  have hfac : ((Fintype.card Player).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [sum_const, nsmul_eq_mul, hc, Nat.cast_mul, mul_div_right_comm, ← weight_mul_factorial
    (card_pos.mpr ⟨i, hi⟩) (card_le_univ T), mul_div_cancel_right₀ _ hfac]

end MathlibExt.GameTheory.ShapleyValue
