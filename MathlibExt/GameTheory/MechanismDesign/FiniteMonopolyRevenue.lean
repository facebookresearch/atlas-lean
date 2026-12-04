/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import MathlibExt.GameTheory.MechanismDesign.RevelationPrinciple
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Finite single-buyer monopoly revenue

For one good and a finite ordered type domain, every feasible, incentive-compatible and
individually rational scalar mechanism earns at most an optimal posted price. Allocation is
an arbitrary probability in `[0, 1]` and payment is an arbitrary real transfer to the seller.
The mass function can vanish on some types; normalized masses give expected revenue. The
inequalities are homogeneous and also apply to unnormalized finite nonnegative weights.

Adjacent downward incentive inequalities telescope from the lowest type's participation
constraint. The resulting upper bound is a weighted sum of inclusive price tails, with
weights given by the jumps in allocation probability. Their total is at most one, so any
remaining weight can be assigned to the zero price. This uses no interval envelope formula.
The same scalar inequalities apply to a bidder's allocation and payment at fixed rival reports.

## References

* S. Hart and N. Nisan, *Approximate Revenue Maximization with Multiple Items*,
  arXiv:1204.1846v2 (2014), §2: the one-good revenue benchmark `sup_{p ≥ 0} p · P(X ≥ p)`.
* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, §5
  (regular case) and §6 (general case): with one bidder and seller value zero, a posted price
  is optimal. The finite-type theorems here are a discrete analogue, proved directly by
  telescoping the discrete incentive constraints instead of using Myerson's integral formulas.
-/

namespace MathlibExt.GameTheory.MechanismDesign.FiniteMonopolyRevenue

open Finset

/-- The finite mass of types whose value is at least the price, including equality. -/
noncomputable def tailMass {ι : Type*} [Fintype ι] (v mass : ι → ℝ) (price : ℝ) : ℝ :=
  ∑ i, if price ≤ v i then mass i else 0

/-- The revenue from posting a price and selling also at equality. -/
noncomputable def postedRevenue {ι : Type*} [Fintype ι] (v mass : ι → ℝ) (price : ℝ) : ℝ :=
  price * tailMass v mass price

/-- The finite weighted sum of truthful transfers to the seller. -/
noncomputable def expectedPayment {ι : Type*} [Fintype ι] (mass payment : ι → ℝ) : ℝ :=
  ∑ i, mass i * payment i

/-- The allocation probability of a posted price, with trade at zero surplus. -/
noncomputable def postedAllocation (price value : ℝ) : ℝ := if price ≤ value then 1 else 0

/-- The transfer to the seller at a posted price, with no payment when there is no trade. -/
noncomputable def postedPayment (price value : ℝ) : ℝ := if price ≤ value then price else 0

/-- A posted price earns price times the inclusive tail mass. -/
theorem expectedPayment_postedPayment {ι : Type*} [Fintype ι]
    (v mass : ι → ℝ) (price : ℝ) :
    expectedPayment mass (fun i => postedPayment price (v i)) = postedRevenue v mass price := by
  rw [expectedPayment, postedRevenue, tailMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : price ≤ v i <;> simp [postedPayment, h, mul_comm]

/-- Truthful utility at a posted price is the larger of zero and the surplus from buying. -/
theorem postedUtility_eq_max (price value : ℝ) :
    value * postedAllocation price value - postedPayment price value = max (value - price) 0 := by
  by_cases h : price ≤ value
  · simp [postedAllocation, postedPayment, h]
  · simp [postedAllocation, postedPayment, h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]

/-- A posted price is incentive compatible: an agent of value `value` gets at most its truthful
utility by reporting `report`. -/
theorem postedPrice_incentiveCompatible (price value report : ℝ) :
    value * postedAllocation price report - postedPayment price report ≤
      value * postedAllocation price value - postedPayment price value := by
  rw [postedUtility_eq_max]
  by_cases h : price ≤ report <;> simp [postedAllocation, postedPayment, h]

/-- A posted price is individually rational, including at its threshold. -/
theorem postedPrice_individuallyRational (price value : ℝ) :
    0 ≤ value * postedAllocation price value - postedPayment price value := by
  rw [postedUtility_eq_max]
  exact le_max_right _ _

/-- A posted price gives a feasible allocation probability. -/
theorem postedPrice_feasible (price value : ℝ) : postedAllocation price value ∈ Set.Icc 0 1 := by
  by_cases h : price ≤ value <;> simp [postedAllocation, h]

variable {ι : Type*} [Fintype ι]

@[simp] theorem postedRevenue_zero (v mass : ι → ℝ) : postedRevenue v mass 0 = 0 := by
  simp [postedRevenue]

/-- Finite tail mass is nonnegative for every nonnegative mass function. -/
theorem tailMass_nonneg (v : ι → ℝ) {mass : ι → ℝ} (hmass : ∀ i, 0 ≤ mass i) (price : ℝ) :
    0 ≤ tailMass v mass price := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs <;> simp [hmass]

private theorem exists_candidate_price {v mass : ι → ℝ} (hmass : ∀ i, 0 ≤ mass i)
    {p : ℝ} (hp : 0 ≤ p) :
    ∃ r, 0 ≤ r ∧ (r = 0 ∨ r ∈ Set.range v) ∧ postedRevenue v mass p ≤ postedRevenue v mass r := by
  classical
  by_cases h : ∃ i, p ≤ v i
  · let s := (univ.image v).filter (p ≤ ·)
    obtain ⟨i, hi⟩ := h
    have hs : s.Nonempty := ⟨v i, mem_filter.mpr ⟨mem_image_of_mem v (mem_univ i), hi⟩⟩
    let r := s.min' hs
    obtain ⟨hrange, hpr⟩ := mem_filter.mp (min'_mem s hs)
    refine ⟨r, hp.trans hpr, Or.inr ?_, ?_⟩
    · simpa using hrange
    have htail : tailMass v mass p = tailMass v mass r := by
      apply Finset.sum_congr rfl
      intro j _
      have hiff : p ≤ v j ↔ r ≤ v j :=
        ⟨fun hj => min'_le s _ (mem_filter.mpr ⟨mem_image_of_mem v (mem_univ j), hj⟩),
          hpr.trans⟩
      simp only [hiff]
    unfold postedRevenue
    rw [← htail]
    exact mul_le_mul_of_nonneg_right hpr (tailMass_nonneg v hmass p)
  · have htail : tailMass v mass p = 0 := by
      simp [tailMass, show ∀ i, ¬ p ≤ v i from fun i hi => h ⟨i, hi⟩]
    exact ⟨0, le_rfl, Or.inl rfl, by simp [postedRevenue, htail]⟩

/-- For nonnegative masses and `0 ≤ R`, if `R` bounds the posted revenue at every nonnegative
reported value, then `R` bounds the posted revenue at every nonnegative price. Types of mass zero
are allowed. -/
theorem postedRevenue_le_of_candidates {v mass : ι → ℝ} (hmass : ∀ i, 0 ≤ mass i)
    {R : ℝ} (hR : 0 ≤ R) (hval : ∀ i, 0 ≤ v i → postedRevenue v mass (v i) ≤ R)
    {p : ℝ} (hp : 0 ≤ p) : postedRevenue v mass p ≤ R := by
  obtain ⟨r, hr, rfl | ⟨i, rfl⟩, hpr⟩ := exists_candidate_price (v := v) hmass hp
  · exact hpr.trans (by simpa using hR)
  · exact hpr.trans (hval i hr)

/-- For nonnegative masses, the posted revenue over all nonnegative prices attains its maximum
at zero or at a reported value. -/
theorem exists_optimal_postedPrice (v : ι → ℝ) {mass : ι → ℝ} (hmass : ∀ i, 0 ≤ mass i) :
    ∃ r, 0 ≤ r ∧ (r = 0 ∨ r ∈ Set.range v) ∧
      ∀ p, 0 ≤ p → postedRevenue v mass p ≤ postedRevenue v mass r := by
  classical
  let s := (insert 0 (univ.image v)).filter (0 ≤ ·)
  have hzero : (0 : ℝ) ∈ s := mem_filter.mpr ⟨mem_insert_self _ _, le_rfl⟩
  obtain ⟨r, hr, hmax⟩ := exists_max_image s (postedRevenue v mass) ⟨0, hzero⟩
  obtain ⟨hcandidate, hr0⟩ := mem_filter.mp hr
  refine ⟨r, hr0, by simpa using hcandidate, ?_⟩
  exact fun p hp => postedRevenue_le_of_candidates hmass (by simpa using hmax 0 hzero)
    (fun i hi => hmax (v i) (mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem v (mem_univ i)),
      hi⟩)) hp

variable {n : ℕ}

private noncomputable def jump (q : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  Fin.cases (q 0) (fun j => q j.succ - q j.castSucc) i

private theorem prefix_succ (j : Fin n) : Iic j.succ = insert j.succ (Iic j.castSucc) := by
  ext i
  rw [mem_insert, mem_Iic, mem_Iic]
  constructor
  · intro h
    rcases eq_or_lt_of_le h with heq | hlt
    · exact Or.inl heq
    · exact Or.inr (by
        change i.val < j.val + 1 at hlt
        change i.val ≤ j.val
        omega)
  · rintro (rfl | h)
    · exact le_rfl
    · exact h.trans (show j.castSucc ≤ j.succ from Nat.le_succ _)

private theorem notMem_prefix_prev (j : Fin n) : j.succ ∉ Iic j.castSucc := by
  rw [mem_Iic]
  exact Nat.not_succ_le_self j.val

private theorem sum_jump (q : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ∑ j ∈ Iic i, jump q j = q i := by
  refine Fin.induction (motive := fun i => ∑ j ∈ Iic i, jump q j = q i) ?_ ?_ i
  · rw [show Iic (0 : Fin (n + 1)) = {0} by ext j; simp]
    simp [jump]
  · intro j hj
    rw [prefix_succ, sum_insert (notMem_prefix_prev j), hj]
    simp [jump]

/-- With strictly increasing values on `Fin (n + 1)`, an incentive-compatible allocation is
monotone. -/
theorem allocation_monotone {v q payment : Fin (n + 1) → ℝ} (hv : StrictMono v)
    (hIC : ∀ i j, v i * q j - payment j ≤ v i * q i - payment i) : Monotone q := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  · have hvalue := hv hij
    by_contra! hq
    have hprod := mul_pos (sub_pos.mpr hvalue) (sub_pos.mpr hq)
    nlinarith only [hIC i j, hIC j i, hprod]

private theorem payment_le_prefix {v q payment : Fin (n + 1) → ℝ}
    (hIC : ∀ i j, v i * q j - payment j ≤ v i * q i - payment i)
    (hIR : 0 ≤ v 0 * q 0 - payment 0) (i : Fin (n + 1)) :
    payment i ≤ ∑ j ∈ Iic i, v j * jump q j := by
  refine Fin.induction (motive := fun i => payment i ≤ ∑ j ∈ Iic i, v j * jump q j) ?_ ?_ i
  · rw [show Iic (0 : Fin (n + 1)) = {0} by ext j; simp, sum_singleton]
    simpa [jump] using sub_nonneg.mp hIR
  · intro j hj
    have hstep : payment j.succ ≤ payment j.castSucc + v j.succ * jump q j.succ := by
      simp only [jump, Fin.cases_succ]
      linarith only [hIC j.succ j.castSucc]
    rw [prefix_succ, sum_insert (notMem_prefix_prev j), add_comm]
    exact hstep.trans (add_le_add_left hj _)

private theorem sum_weighted_prefix (v q mass : Fin (n + 1) → ℝ) (hv : StrictMono v) :
    (∑ i, mass i * ∑ j ∈ Iic i, v j * jump q j) =
      ∑ j, jump q j * postedRevenue v mass (v j) := by
  calc
    _ = ∑ i, ∑ j, if j ≤ i then mass i * (v j * jump q j) else 0 := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum, ← sum_filter]
      congr 1
      ext j
      simp
    _ = ∑ j, ∑ i, if j ≤ i then mass i * (v j * jump q j) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [postedRevenue, tailMass, ← mul_assoc, mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [hv.le_iff_le]
      split_ifs <;> simp [mul_left_comm, mul_comm]

/-- Let the values on `Fin (n + 1)` be strictly increasing, the masses nonnegative, and the
allocation satisfy `0 ≤ q 0` and `q (Fin.last n) ≤ 1`. If the mechanism is incentive compatible
and individually rational at the lowest type, then its expected payment is at most
`∑ i, w i * postedRevenue v mass (v i)` for some nonnegative weights `w` with `∑ i, w i ≤ 1`. -/
theorem exists_threshold_mixture_bound {v q payment mass : Fin (n + 1) → ℝ}
    (hv : StrictMono v) (hq0 : 0 ≤ q 0) (hq1 : q (Fin.last n) ≤ 1)
    (hIC : ∀ i j, v i * q j - payment j ≤ v i * q i - payment i)
    (hIR : 0 ≤ v 0 * q 0 - payment 0) (hmass : ∀ i, 0 ≤ mass i) :
    ∃ w : Fin (n + 1) → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) ≤ 1 ∧
      expectedPayment mass payment ≤ ∑ i, w i * postedRevenue v mass (v i) := by
  have hmono := allocation_monotone hv hIC
  have hw : ∀ i, 0 ≤ jump q i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [jump] using hq0
    · simp only [jump, Fin.cases_succ, sub_nonneg]
      exact hmono (show j.castSucc ≤ j.succ from Nat.le_succ _)
  have huniv : Iic (Fin.last n) = univ := by
    ext i
    simp [Fin.le_last]
  have hsum := sum_jump q (Fin.last n)
  rw [huniv] at hsum
  refine ⟨jump q, hw, hsum.le.trans hq1, ?_⟩
  rw [← sum_weighted_prefix v q mass hv]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (payment_le_prefix hIC hIR i) (hmass i)

/-- Let the values on `Fin (n + 1)` be strictly increasing and the masses nonnegative. If `R`
bounds the posted revenue at every nonnegative price, then `R` bounds the expected payment of
every incentive-compatible, individually rational mechanism with allocations in `[0, 1]`. Values
and transfers may be signed. -/
theorem expectedPayment_le_of_postedRevenue_le {v q payment mass : Fin (n + 1) → ℝ}
    (hv : StrictMono v) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hIC : ∀ i j, v i * q j - payment j ≤ v i * q i - payment i)
    (hIR : ∀ i, 0 ≤ v i * q i - payment i) (hmass : ∀ i, 0 ≤ mass i)
    {R : ℝ} (hR : ∀ p, 0 ≤ p → postedRevenue v mass p ≤ R) :
    expectedPayment mass payment ≤ R := by
  obtain ⟨w, hw, hsum, hpay⟩ :=
    exists_threshold_mixture_bound hv (hq 0).1 (hq (Fin.last n)).2 hIC (hIR 0) hmass
  have hR0 : 0 ≤ R := by simpa using hR 0 le_rfl
  have hprice (i : Fin (n + 1)) : postedRevenue v mass (v i) ≤ R := by
    rcases le_total 0 (v i) with hi | hi
    · exact hR _ hi
    · exact (mul_nonpos_of_nonpos_of_nonneg hi (tailMass_nonneg v hmass _)).trans hR0
  calc
    _ ≤ ∑ i, w i * postedRevenue v mass (v i) := hpay
    _ ≤ ∑ i, w i * R := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hprice i) (hw i)
    _ ≤ R := by
      rw [← sum_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsum hR0

/-- Let the values on `Fin (n + 1)` be strictly increasing and the masses nonnegative. Some
price `p ≥ 0`, equal to zero or to a reported value, maximizes the posted revenue over all
nonnegative prices; its posted mechanism has allocations in `[0, 1]`, is incentive compatible and
individually rational, and earns at least the expected payment of every incentive-compatible,
individually rational mechanism with allocations in `[0, 1]`. -/
theorem exists_optimal_postedMechanism (v : Fin (n + 1) → ℝ) (hv : StrictMono v)
    {mass : Fin (n + 1) → ℝ} (hmass : ∀ i, 0 ≤ mass i) :
    ∃ p, 0 ≤ p ∧ (p = 0 ∨ p ∈ Set.range v) ∧
      (∀ r, 0 ≤ r → postedRevenue v mass r ≤ postedRevenue v mass p) ∧
      (∀ i, postedAllocation p (v i) ∈ Set.Icc 0 1) ∧
      (∀ i j, v i * postedAllocation p (v j) - postedPayment p (v j) ≤
        v i * postedAllocation p (v i) - postedPayment p (v i)) ∧
      (∀ i, 0 ≤ v i * postedAllocation p (v i) - postedPayment p (v i)) ∧
      ∀ (q payment : Fin (n + 1) → ℝ), (∀ i, q i ∈ Set.Icc 0 1) →
        (∀ i j, v i * q j - payment j ≤ v i * q i - payment i) →
        (∀ i, 0 ≤ v i * q i - payment i) →
        expectedPayment mass payment ≤ expectedPayment mass (fun i => postedPayment p (v i)) := by
  obtain ⟨p, hp, hcand, hmax⟩ := exists_optimal_postedPrice v hmass
  refine ⟨p, hp, hcand, hmax, fun i => postedPrice_feasible p (v i),
    fun i j => postedPrice_incentiveCompatible p (v i) (v j),
    fun i => postedPrice_individuallyRational p (v i), ?_⟩
  intro q payment hq hIC hIR
  rw [expectedPayment_postedPayment]
  exact expectedPayment_le_of_postedRevenue_le hv hq hIC hIR hmass hmax

/-- If the allocation is the posted allocation at the price `v k` of some type `k`, then every
payment rule that makes the mechanism incentive compatible and individually rational charges
each type at most the posted payment at that price. -/
theorem payment_le_postedPayment_of_threshold {τ : Type*} {v q payment : τ → ℝ} (k : τ)
    (hq : ∀ i, q i = postedAllocation (v k) (v i))
    (hIC : ∀ i j, v i * q j - payment j ≤ v i * q i - payment i)
    (hIR : ∀ i, 0 ≤ v i * q i - payment i) (i : τ) :
    payment i ≤ postedPayment (v k) (v i) := by
  have hk : q k = 1 := by simp [hq k, postedAllocation]
  by_cases hi : v k ≤ v i
  · have hqi : q i = 1 := by simp [hq i, postedAllocation, hi]
    have hsame := hIC i k
    have hir := hIR k
    rw [hk, hqi] at hsame
    rw [hk] at hir
    simp only [postedPayment, ite_eq_left hi]
    linarith only [hsame, hir]
  · have hir := hIR i
    simpa [hq i, postedAllocation, postedPayment, hi] using hir

/-- If a profile mechanism is dominant-strategy incentive compatible for the quasilinear
utilities `v j t * q j o - payment j o`, then at any fixed reports of the other agents, agent `i`
of type `t` gets at most its truthful utility by reporting `r`. -/
theorem fixedRivals_incentiveCompatible {κ : Type*} [DecidableEq κ] {Θ : κ → Type*}
    {O : Type*} {mechanism : (∀ j, Θ j) → O}
    {v : ∀ j, Θ j → ℝ} {q payment : κ → O → ℝ}
    (hDSIC : IsDominantStrategyIncentiveCompatible
      (fun j t o => v j t * q j o - payment j o) mechanism)
    (i : κ) (profile : ∀ j, Θ j) (t r : Θ i) :
    v i t * q i (mechanism (Function.update profile i r)) -
        payment i (mechanism (Function.update profile i r)) ≤
      v i t * q i (mechanism (Function.update profile i t)) -
        payment i (mechanism (Function.update profile i t)) := by
  simpa only [Function.update_self, Function.update_idem] using
    hDSIC i (Function.update profile i t) r

end MathlibExt.GameTheory.MechanismDesign.FiniteMonopolyRevenue
