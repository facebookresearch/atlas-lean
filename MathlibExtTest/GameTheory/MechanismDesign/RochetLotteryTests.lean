/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.RochetLottery
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.RochetLottery

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.RochetLottery

/-! ## Exercises -/

-- Summing the deviations of an implemented rule round a three-cycle: each incentive
-- constraint bounds one gain below by a price difference, and the prices cancel.
example {T : Type*} (u : T → T → ℝ) (p : T → ℝ) (hp : IsImplementedBy u p) (x y z : T) :
    0 ≤ gain u x y + gain u y z + gain u z x := by
  have h₁ := hp y x
  have h₂ := hp z y
  have h₃ := hp x z
  simp only [gain]
  linarith

/-! ## Repeated nodes -/

-- Cycles with repeated nodes are part of the definition: `x → y → x → y → x`.
example {T : Type*} (u : T → T → ℝ) (hcm : IsCyclicallyMonotone u) (x y : T) :
    0 ≤ 2 * (gain u x y + gain u y x) := by
  have h := hcm 4 ![x, y, x, y, x] rfl
  simp [walkGain, Fin.sum_univ_four] at h
  linarith

/-! ## Cycle conventions -/

-- Closed walks of length `0` and `1` have total gain `0`.
example {T : Type*} (u : T → T → ℝ) (c : Fin 1 → T) : walkGain u c = 0 := by
  simp [walkGain]

example {T : Type*} (u : T → T → ℝ) (c : Fin 2 → T) (hc : c (Fin.last 1) = c 0) :
    walkGain u c = 0 := by
  have h1 : c 1 = c 0 := hc
  simp [walkGain, gain, h1]

-- On the closed walk `x → y → z → x` the destination-valued total equals the source-valued
-- sum of the published form; the sums agree after reindexing the self-utility terms.
example {T : Type*} (u : T → T → ℝ) (x y z : T) :
    walkGain u ![x, y, z, x] = (u x x - u y x) + (u y y - u z y) + (u z z - u x z) := by
  rw [walkGain_eq_sum_source u ![x, y, z, x] rfl]
  simp [Fin.sum_univ_three]
  ring

/-! ## Empty and singleton domains -/

-- On the empty type set every lottery rule is implementable: there is no cycle.
example (f : (∅ : Set (Fin 2 → ℝ)) → Convexity.StdSimplex ℝ (Fin 2)) :
    ∃ p, IsImplementedBy (lotteryUtility f) p :=
  (exists_price_iff_isCyclicallyMonotone f).2 fun _ c _ ↦ False.elim (c 0).2

-- On a singleton every lottery rule is implementable: every step of a cycle is trivial.
example (v₀ : Fin 2 → ℝ) (f : ({v₀} : Set (Fin 2 → ℝ)) → Convexity.StdSimplex ℝ (Fin 2)) :
    ∃ p, IsImplementedBy (lotteryUtility f) p := by
  refine (exists_price_iff_isCyclicallyMonotone f).2 fun n c _ ↦
    le_of_eq (Finset.sum_eq_zero fun k _ ↦ ?_).symm
  rw [Subsingleton.elim (c k.castSucc) (c k.succ)]
  simp [gain]

-- The sufficiency direction of the published form: for a constant lottery rule the sum in
-- (3) vanishes after reindexing by `finRotate k`.
example {D : Set (Fin 3 → ℝ)} (q : Convexity.StdSimplex ℝ (Fin 3)) :
    ∃ p : D → ℝ, ∀ v w : D,
      ∑ a, (v : Fin 3 → ℝ) a * ((fun _ ↦ q) w : Convexity.StdSimplex ℝ (Fin 3)).weights a - p w ≤
        ∑ a, (v : Fin 3 → ℝ) a * ((fun _ ↦ q) v : Convexity.StdSimplex ℝ (Fin 3)).weights a - p v :=
  (rochet_wrap fun _ ↦ q).2 fun k _ v ↦ by
    have h := Equiv.sum_comp (finRotate k) (fun i ↦ ∑ a, (v i : Fin 3 → ℝ) a * q.weights a)
    simp only [sub_mul, Finset.sum_sub_distrib, h, sub_self, le_refl]

/-! ## Pairwise weak monotonicity without cyclic monotonicity

Three types in `ℝ^3`. Each type values its own alternative at 1, the preceding alternative
at 2 and the following one at 0, and the rule gives each type its own alternative for sure.
Every two-type comparison holds with equality, but the cycle `0 → 1 → 2 → 0` loses 3, so no
price implements the rule. These are the three types of the
deterministic example in `SocialChoiceMonotonicityTests`, here as a lottery rule. -/

private def reportFn (t a : Fin 3) : ℝ :=
  if a = t then 1
  else if (t = 0 ∧ a = 2) ∨ (t = 1 ∧ a = 0) ∨ (t = 2 ∧ a = 1) then 2 else 0

private def domain : Set (Fin 3 → ℝ) := Set.range reportFn

private def report (t : Fin 3) : domain := ⟨reportFn t, ⟨t, rfl⟩⟩

private theorem reportFn_injective : Function.Injective reportFn := by
  intro a b h
  by_contra hab
  have hd := congrFun h a
  have ha : reportFn a a = 1 := by simp [reportFn]
  rw [ha, reportFn, ite_eq_right hab] at hd
  split at hd <;> norm_num at hd

private noncomputable def ownIndex (w : domain) : Fin 3 := Classical.choose w.property

private theorem ownIndex_report (t : Fin 3) : ownIndex (report t) = t :=
  reportFn_injective (Classical.choose_spec (report t).property)

private theorem eq_report (w : domain) : ∃ t, w = report t := by
  obtain ⟨t, ht⟩ := w.property
  exact ⟨t, Subtype.ext ht.symm⟩

private noncomputable def ownLottery (w : domain) : Convexity.StdSimplex ℝ (Fin 3) :=
  Convexity.StdSimplex.single (ownIndex w)

private theorem lotteryUtility_report (s t : Fin 3) :
    lotteryUtility ownLottery (report s) (report t) = reportFn s t := by
  classical
  simp only [lotteryUtility, ownLottery, ownIndex_report]
  simp [expectedValue, report, Finsupp.single_apply]

-- Every two-type comparison holds.
example (v w : domain) :
    0 ≤ gain (lotteryUtility ownLottery) w v + gain (lotteryUtility ownLottery) v w := by
  obtain ⟨s, rfl⟩ := eq_report v
  obtain ⟨t, rfl⟩ := eq_report w
  simp only [gain, lotteryUtility_report]
  fin_cases s <;> fin_cases t <;> norm_num [reportFn]

private theorem not_isCyclicallyMonotone_ownLottery :
    ¬ IsCyclicallyMonotone (lotteryUtility ownLottery) := by
  intro h
  have hc := h 3 ![report 0, report 1, report 2, report 0] rfl
  simp only [walkGain, Fin.sum_univ_three, gain] at hc
  change (0 : ℝ) ≤
    (lotteryUtility ownLottery (report 1) (report 1) -
        lotteryUtility ownLottery (report 1) (report 0)) +
      (lotteryUtility ownLottery (report 2) (report 2) -
        lotteryUtility ownLottery (report 2) (report 1)) +
      (lotteryUtility ownLottery (report 0) (report 0) -
        lotteryUtility ownLottery (report 0) (report 2)) at hc
  simp only [lotteryUtility_report] at hc
  norm_num [reportFn] at hc

-- No price implements the point-mass lottery rule.
example : ¬ ∃ p, IsImplementedBy (lotteryUtility ownLottery) p := by
  rw [exists_price_iff_isCyclicallyMonotone]
  exact not_isCyclicallyMonotone_ownLottery

-- The same failure in the published form (3): `k = 3` and `v = (0, 1, 2)`, wrapping to `0`.
example : ¬ ∃ p : domain → ℝ, ∀ v w : domain,
    ∑ a, (v : Fin 3 → ℝ) a * (ownLottery w).weights a - p w ≤
      ∑ a, (v : Fin 3 → ℝ) a * (ownLottery v).weights a - p v := by
  rw [rochet_wrap]
  intro h
  have h3 := h 3 (by norm_num) ![report 0, report 1, report 2]
  simp only [← lotteryUtility_sub, Fin.sum_univ_three] at h3
  have r₀ : finRotate 3 0 = 1 := by decide
  have r₁ : finRotate 3 1 = 2 := by decide
  have r₂ : finRotate 3 2 = 0 := by decide
  rw [r₀, r₁, r₂] at h3
  change (0 : ℝ) ≤
    (lotteryUtility ownLottery (report 0) (report 0) -
        lotteryUtility ownLottery (report 1) (report 0)) +
      (lotteryUtility ownLottery (report 1) (report 1) -
        lotteryUtility ownLottery (report 2) (report 1)) +
      (lotteryUtility ownLottery (report 2) (report 2) -
        lotteryUtility ownLottery (report 0) (report 2)) at h3
  simp only [lotteryUtility_report] at h3
  norm_num [reportFn] at h3

/-! ## A randomized rule

Valuations `(0, t)` for `t = 0, 1, 2` value an item (alternative `1`) at `t`. The rule sells
the item with probability `0`, `1/2` and `1`, so type `1` gets a genuine lottery. The price
`(0, 1/2, 3/2)` implements it. -/

private def itemType (t : Fin 3) : Fin 2 → ℝ := ![0, ((t : ℕ) : ℝ)]

private def itemTypes : Set (Fin 2 → ℝ) := Set.range itemType

private def itemReport (t : Fin 3) : itemTypes := ⟨itemType t, ⟨t, rfl⟩⟩

private theorem itemType_injective : Function.Injective itemType := by
  intro s t h
  have h₁ := congrFun h 1
  simp only [itemType, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_inj] at h₁
  exact Fin.ext h₁

private noncomputable def itemIndex (w : itemTypes) : Fin 3 := Classical.choose w.property

private theorem itemIndex_report (t : Fin 3) : itemIndex (itemReport t) = t :=
  itemType_injective (Classical.choose_spec (itemReport t).property)

private theorem eq_itemReport (w : itemTypes) : ∃ t, w = itemReport t := by
  obtain ⟨t, ht⟩ := w.property
  exact ⟨t, Subtype.ext ht.symm⟩

private noncomputable def sellProb (t : Fin 3) : ℝ := ![0, 1 / 2, 1] t

private theorem sellProb_nonneg (t : Fin 3) : 0 ≤ sellProb t := by
  fin_cases t <;> norm_num [sellProb]

private theorem sellProb_le_one (t : Fin 3) : sellProb t ≤ 1 := by
  fin_cases t <;> norm_num [sellProb]

-- No sale with probability `1 - sellProb t`, sale with probability `sellProb t`.
private noncomputable def sellLottery (w : itemTypes) : Convexity.StdSimplex ℝ (Fin 2) :=
  Convexity.StdSimplex.duple 0 1 (sub_nonneg.2 (sellProb_le_one (itemIndex w)))
    (sellProb_nonneg (itemIndex w)) (sub_add_cancel 1 _)

-- Type `1` gets a lottery that is not a point mass.
example : (sellLottery (itemReport 1)).weights 0 = 1 / 2 ∧
    (sellLottery (itemReport 1)).weights 1 = 1 / 2 := by
  simp [sellLottery, itemIndex_report, sellProb]
  norm_num

private theorem utility_item (s t : Fin 3) :
    lotteryUtility sellLottery (itemReport s) (itemReport t) = (s : ℕ) * sellProb t := by
  simp only [lotteryUtility, sellLottery, itemIndex_report]
  simp [expectedValue, itemReport, itemType, Fin.sum_univ_two]

private noncomputable def itemPrice (t : Fin 3) : ℝ := ![0, 1 / 2, 3 / 2] t

-- The explicit price implements the randomized rule.
private theorem itemPrice_implements :
    IsImplementedBy (lotteryUtility sellLottery) (fun w ↦ itemPrice (itemIndex w)) := by
  intro v w
  obtain ⟨s, rfl⟩ := eq_itemReport v
  obtain ⟨t, rfl⟩ := eq_itemReport w
  simp only [utility_item, itemIndex_report]
  fin_cases s <;> fin_cases t <;> norm_num [sellProb, itemPrice]

example : ∃ p : itemTypes → ℝ, ∀ v w : itemTypes,
    ∑ a, (v : Fin 2 → ℝ) a * (sellLottery w).weights a - p w ≤
      ∑ a, (v : Fin 2 → ℝ) a * (sellLottery v).weights a - p v :=
  ⟨_, itemPrice_implements⟩

private theorem isCyclicallyMonotone_sell : IsCyclicallyMonotone (lotteryUtility sellLottery) :=
  (exists_price_iff_isCyclicallyMonotone sellLottery).1 ⟨_, itemPrice_implements⟩

-- Hence the published cycle condition (3) holds for the randomized rule.
example : ∀ k, 2 ≤ k → ∀ v : Fin k → itemTypes,
    0 ≤ ∑ i : Fin k, ∑ a, ((v i : Fin 2 → ℝ) a - (v (finRotate k i) : Fin 2 → ℝ) a) *
      (sellLottery (v i)).weights a :=
  (rochet_wrap sellLottery).1 ⟨_, itemPrice_implements⟩

end MathlibExtTest.GameTheory.MechanismDesign.RochetLottery
