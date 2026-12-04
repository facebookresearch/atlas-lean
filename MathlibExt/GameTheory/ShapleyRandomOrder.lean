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

## Main definitions

* `predecessors e i`: the players arriving before `i` in the order `e`.
* `orderPrefix e k`: the players in the first `k` positions of `e`.
* `marginalVector v e`: each player's marginal contribution to its predecessors in `e`.

## Main results

* `card_orders_predecessors_eq`: `|S|! (n - 1 - |S|)!` orders give `i ∉ S` the predecessors `S`;
  `card_orders_predecessors_eq_of_mem`: none do when `i ∈ S`.
* `sum_marginalVector_orderPrefix`, `sum_marginalVector`: the marginal contributions along any
  prefix of any order telescope to the prefix's worth, and in total to `v(N)`.
* `shapleyFormula_eq_average_marginal`, `shapleyFormula_eq_average_marginalVector`: Shapley's
  subset formula is the average of the marginal vectors over all orders.

## References

* Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press (1994),
  Definition 291.2 and p. 291 (orders of arrival and marginal contributions).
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

/-- **Predecessors in an order of arrival.** For an enumeration `e : Fin n ≃ Player` of the
players, read as the order in which they arrive (`e r` is the player in position `r`), the
predecessors of `i` are the players whose position is strictly smaller than that of `i`. This is
the coalition `S_i(R)` of Osborne and Rubinstein, *A Course in Game Theory* (1994), p. 291, the
set of players preceding `i` in the ordering `R`. -/
@[expose] public def predecessors (e : Fin (Fintype.card Player) ≃ Player) (i : Player) :
    Finset Player :=
  univ.filter fun j => e.symm j < e.symm i

/-- A player precedes `i` exactly when its position is smaller than that of `i`. -/
public theorem mem_predecessors (e : Fin (Fintype.card Player) ≃ Player) (i j : Player) :
    j ∈ predecessors e i ↔ e.symm j < e.symm i := by
  simp [predecessors]

/-- No player precedes itself. -/
public theorem notMem_predecessors_self (e : Fin (Fintype.card Player) ≃ Player) (i : Player) :
    i ∉ predecessors e i := by
  simp [mem_predecessors]

/-- The number of predecessors of `i` is the position of `i`. -/
public theorem card_predecessors (e : Fin (Fintype.card Player) ≃ Player) (i : Player) :
    (predecessors e i).card = (e.symm i).val := by
  have E : ↥(predecessors e i) ≃ ↥(Iio (e.symm i)) :=
    e.symm.subtypeEquiv fun j => (mem_predecessors e i j).trans mem_Iio.symm
  simpa only [Fintype.card_coe, Fin.card_Iio] using Fintype.card_congr E

/-- **Prefix of an order of arrival.** The players in the first `k` positions of the order `e`. -/
@[expose] public def orderPrefix (e : Fin (Fintype.card Player) ≃ Player) (k : ℕ) :
    Finset Player :=
  univ.filter fun j => (e.symm j : ℕ) < k

/-- A player is in the prefix of length `k` exactly when its position is below `k`. -/
public theorem mem_orderPrefix (e : Fin (Fintype.card Player) ≃ Player) (k : ℕ) (j : Player) :
    j ∈ orderPrefix e k ↔ (e.symm j : ℕ) < k := by
  simp [orderPrefix]

/-- The empty prefix has no players. -/
public theorem orderPrefix_zero (e : Fin (Fintype.card Player) ≃ Player) :
    orderPrefix e 0 = ∅ := by
  ext j
  simp [mem_orderPrefix]

/-- A prefix at least as long as the order holds every player. -/
public theorem orderPrefix_of_card_le (e : Fin (Fintype.card Player) ≃ Player) {k : ℕ}
    (hk : Fintype.card Player ≤ k) : orderPrefix e k = univ := by
  ext j
  simpa [mem_orderPrefix] using lt_of_lt_of_le (e.symm j).isLt hk

/-- The predecessors of `i` form the prefix ending just before the position of `i`. -/
public theorem predecessors_eq_orderPrefix (e : Fin (Fintype.card Player) ≃ Player)
    (i : Player) : predecessors e i = orderPrefix e (e.symm i) := by
  ext j
  rw [mem_predecessors, mem_orderPrefix, Fin.lt_def]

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

/-- The prefix of length `k + 1` adds the player in position `k` to the prefix of length `k`. -/
public theorem orderPrefix_succ (e : Fin (Fintype.card Player) ≃ Player)
    (k : Fin (Fintype.card Player)) :
    orderPrefix e (k.val + 1) = insert (e k) (orderPrefix e k.val) := by
  ext j
  have h : j = e k ↔ (e.symm j).val = k.val := by
    rw [← Fin.ext_iff, Equiv.symm_apply_eq]
  rw [mem_insert, mem_orderPrefix, mem_orderPrefix, h]
  omega

/-- **Number of orders with a given predecessor coalition.** For a player `i` and a coalition
`S` with `i ∉ S` among `n` players, exactly `|S|! (n - 1 - |S|)!` orders give `i` the
predecessors `S`: the members of `S` fill the first `|S|` positions in any order, `i` comes next,
and the remaining players fill the rest in any order (Jain and Mahdian, “Cost Sharing,”
*Algorithmic Game Theory* (2007), §15.6.1, p. 403). When `i ∈ S` there is no such order
(`card_orders_predecessors_eq_of_mem`). -/
public theorem card_orders_predecessors_eq (i : Player) (S : Finset Player) (hi : i ∉ S) :
    Fintype.card {e : Fin (Fintype.card Player) ≃ Player // predecessors e i = S} =
      S.card.factorial * (Fintype.card Player - 1 - S.card).factorial := by
  -- The rank of `i` is forced by the size of `S`. Remove that rank and `i`, then split the
  -- remaining positions and players into their predecessor and successor blocks.
  classical
  have hS : S.card < Fintype.card Player := by
    simpa only [Fintype.card_coe] using Fintype.card_subtype_lt (p := fun j : Player => j ∈ S) hi
  let k : Fin (Fintype.card Player) := ⟨S.card, hS⟩
  let d := Equiv.optionSubtypeNe k
  let p : {r : Fin (Fintype.card Player) // r ≠ k} → Prop := fun r => r.val < k
  let q : {j : Player // j ≠ i} → Prop := fun j => j.val ∈ S
  let e₁ : {e : Order Player // predecessors e i = S} ≃
      {e : Option {r : Fin (Fintype.card Player) // r ≠ k} ≃ Player //
        e none = i ∧ ∀ r, p r ↔ e (some r) ∈ S} := by
    apply Equiv.subtypeEquiv (Equiv.equivCongr d.symm (Equiv.refl Player))
    intro e
    change predecessors e i = S ↔ e (d none) = i ∧ ∀ r, p r ↔ e (d (some r)) ∈ S
    simp only [d, Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some]
    constructor
    · intro h
      have hk : e.symm i = k := Fin.ext (by rw [← card_predecessors e i, h])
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

/-- **No order makes a player its own predecessor.** If `i ∈ S`, no order gives `i` the
predecessor coalition `S`. -/
public theorem card_orders_predecessors_eq_of_mem (i : Player) (S : Finset Player) (hi : i ∈ S) :
    Fintype.card {e : Fin (Fintype.card Player) ≃ Player // predecessors e i = S} = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun e => notMem_predecessors_self e.val i (by rw [e.prop]; exact hi)⟩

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
  let coalition (e : Order Player) := insert i (predecessors e i)
  let marginal (T : Finset Player) := v.charFun ↑T - v.charFun ↑(T.erase i)
  have hnot (e : Order Player) : i ∉ predecessors e i := by simp [mem_predecessors]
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
  have hfiber (e : Order Player) : coalition e = T ↔ predecessors e i = T.erase i := by
    constructor
    · intro h
      simpa only [coalition, erase_insert (hnot e)] using congrArg (·.erase i) h
    · intro h
      change insert i (predecessors e i) = T
      rw [h, insert_erase hi]
  have hc : (univ.filter fun e : Order Player => coalition e = T).card =
      (T.card - 1).factorial * (Fintype.card Player - T.card).factorial := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquivRight hfiber),
      card_orders_predecessors_eq i (T.erase i) (notMem_erase _ _), card_erase_of_mem hi,
      show Fintype.card Player - 1 - (T.card - 1) = Fintype.card Player - T.card by
        have := card_pos.mpr ⟨i, hi⟩
        omega]
  have hfac : ((Fintype.card Player).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [sum_const, nsmul_eq_mul, hc, Nat.cast_mul, mul_div_right_comm, ← weight_mul_factorial
    (card_pos.mpr ⟨i, hi⟩) (card_le_univ T), mul_div_cancel_right₀ _ hfac]

/-- **Marginal vector of an order of arrival.** For a game `v` and an order `e`, each player `i`
receives its marginal contribution `v(P ∪ {i}) - v(P)` on joining its predecessors `P`. This is
the payoff vector `Δ_i(S_i(R))` of Osborne and Rubinstein, *A Course in Game Theory* (1994),
p. 291, before averaging in Definition 291.2; see also Jain and Mahdian, “Cost Sharing,”
*Algorithmic Game Theory* (2007), §15.6.1. -/
@[expose] public noncomputable def marginalVector (v : CoopGame Player)
    (e : Fin (Fintype.card Player) ≃ Player) (i : Player) : ℝ :=
  v.charFun ↑(insert i (predecessors e i)) - v.charFun ↑(predecessors e i)

/-- **Shapley's formula averages the marginal vectors.** For a normalized real-valued game on
`n` players, `shapleyFormula v i` is the average over all `n!` orders of the marginal
contribution of `i` (Osborne and Rubinstein 1994, Definition 291.2; Jain and Mahdian 2007,
§15.6.1, p. 403). This restates `shapleyFormula_eq_average_marginal` with `marginalVector`. -/
public theorem shapleyFormula_eq_average_marginalVector (v : CoopGame Player) (i : Player) :
    shapleyFormula v i =
      (∑ e : Fin (Fintype.card Player) ≃ Player, marginalVector v e i) /
        (Fintype.card Player).factorial :=
  shapleyFormula_eq_average_marginal v i

/-- **Telescoping along a prefix.** For every order `e` and every `k ≤ n`, the marginal
contributions of the first `k` players in `e` add up to the worth of the coalition they form. No
monotonicity or superadditivity of `v` is needed. -/
public theorem sum_marginalVector_orderPrefix (v : CoopGame Player)
    (e : Fin (Fintype.card Player) ≃ Player) {k : ℕ} (hk : k ≤ Fintype.card Player) :
    ∑ i ∈ orderPrefix e k, marginalVector v e i = v.charFun ↑(orderPrefix e k) := by
  induction k with
  | zero => simp [orderPrefix_zero, v.empty]
  | succ k ih =>
    let r : Fin (Fintype.card Player) := ⟨k, hk⟩
    have hnot : e r ∉ orderPrefix e k := by simp [mem_orderPrefix, r]
    have hpred : predecessors e (e r) = orderPrefix e k := by
      simp [predecessors_eq_orderPrefix, r]
    rw [orderPrefix_succ e r, sum_insert hnot, ih (Nat.le_of_succ_le hk), marginalVector, hpred]
    ring

/-- **Every marginal vector is efficient.** For every order `e`, the marginal contributions of
all players add up to the worth of the grand coalition, also when there are no players. -/
public theorem sum_marginalVector (v : CoopGame Player)
    (e : Fin (Fintype.card Player) ≃ Player) :
    ∑ i, marginalVector v e i = v.charFun Set.univ := by
  simpa [orderPrefix_of_card_le e le_rfl] using sum_marginalVector_orderPrefix v e le_rfl

end MathlibExt.GameTheory.ShapleyValue
