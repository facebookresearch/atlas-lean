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

-- The same inequality is the closed walk `x → y → z → x` of the necessity theorem.
example {T : Type*} (u : T → T → ℝ) (p : T → ℝ) (hp : IsImplementedBy u p) (x y z : T) :
    0 ≤ gain u x y + gain u y z + gain u z x := by
  simpa [walkGain, Fin.sum_univ_three, add_assoc] using
    hp.isCyclicallyMonotone 3 ![x, y, z, x] rfl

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
      (v : Fin 3 → ℝ) ⬝ᵥ ((fun _ ↦ q) w : Convexity.StdSimplex ℝ (Fin 3)).weights - p w ≤
        (v : Fin 3 → ℝ) ⬝ᵥ ((fun _ ↦ q) v : Convexity.StdSimplex ℝ (Fin 3)).weights - p v :=
  (rochet_wrap fun _ ↦ q).2 fun k _ v ↦ by
    have h := Equiv.sum_comp (finRotate k) (fun i ↦ (v i : Fin 3 → ℝ) ⬝ᵥ q.weights)
    simp only [sub_dotProduct, Finset.sum_sub_distrib, h, sub_self, le_refl]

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
  simp [dotProduct, report, Finsupp.single_apply]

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
    (v : Fin 3 → ℝ) ⬝ᵥ (ownLottery w).weights - p w ≤
      (v : Fin 3 → ℝ) ⬝ᵥ (ownLottery v).weights - p v := by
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
  simp [dotProduct, itemReport, itemType, Fin.sum_univ_two]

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
    (v : Fin 2 → ℝ) ⬝ᵥ (sellLottery w).weights - p w ≤
      (v : Fin 2 → ℝ) ⬝ᵥ (sellLottery v).weights - p v :=
  ⟨_, itemPrice_implements⟩

private theorem isCyclicallyMonotone_sell : IsCyclicallyMonotone (lotteryUtility sellLottery) :=
  (exists_price_iff_isCyclicallyMonotone sellLottery).1 ⟨_, itemPrice_implements⟩

-- Hence the published cycle condition (3) holds for the randomized rule.
example : ∀ k, 2 ≤ k → ∀ v : Fin k → itemTypes,
    0 ≤ ∑ i : Fin k, ((v i : Fin 2 → ℝ) - (v (finRotate k i) : Fin 2 → ℝ)) ⬝ᵥ
      (sellLottery (v i)).weights :=
  (rochet_wrap sellLottery).1 ⟨_, itemPrice_implements⟩

/-! ## The Rochet price

The exercises below reconstruct a price from anchored path costs. -/

-- The anchored price is squeezed between the return edge and the direct edge, and it
-- implements the rule.
example {T : Type*} (u : T → T → ℝ) (hcm : IsCyclicallyMonotone u) (a v : T) :
    -gain u v a ≤ price u a v ∧ price u a v ≤ gain u a v ∧ IsImplementedBy u (price u a) :=
  ⟨neg_gain_le_price hcm a v, price_le_gain hcm a v, isImplementedBy_price hcm a⟩

-- A walk may revisit its anchor; the price is at most the total of `a → a → v`.
example {T : Type*} (u : T → T → ℝ) (hcm : IsCyclicallyMonotone u) (a v : T) :
    price u a v ≤ gain u a a + gain u a v :=
  csInf_le (SocialChoiceMonotonicity.pathCosts_bddBelow hcm a v)
    ⟨2, ![a, a, v], rfl, rfl, by simp [Fin.sum_univ_two]⟩

-- The anchor has price zero.
example {T : Type*} (u : T → T → ℝ) (hcm : IsCyclicallyMonotone u) (a : T) :
    price u a a = 0 :=
  price_self hcm a

/-! ### The randomized rule's Rochet price

The price `(0, 1/2, 3/2)` above is exactly the Rochet price anchored at type `0`: for type `2`
the walk `0 → 1 → 2` (total `3/2`) beats the direct step `0 → 2` (total `2`). -/

-- The anchor, type `0`, has price `0`.
example : price (lotteryUtility sellLottery) (itemReport 0) (itemReport 0) = 0 :=
  price_self isCyclicallyMonotone_sell _

-- The Rochet price of type `1` is the direct-step gain `1/2`.
example : price (lotteryUtility sellLottery) (itemReport 0) (itemReport 1) = 1 / 2 := by
  apply le_antisymm
  · have h := price_le_gain isCyclicallyMonotone_sell (itemReport 0) (itemReport 1)
    simp only [gain, utility_item] at h
    norm_num [sellProb] at h
    exact h
  · have h := itemPrice_implements.sub_le_price (itemReport 0) (itemReport 1)
    simpa [itemIndex_report, itemPrice] using h

-- The direct step to type `2` costs `2` ...
example : gain (lotteryUtility sellLottery) (itemReport 0) (itemReport 2) = 2 := by
  simp only [gain, utility_item]
  norm_num [sellProb]

-- ... but the Rochet price of type `2` is `3/2`, attained by the walk `0 → 1 → 2`.
example : price (lotteryUtility sellLottery) (itemReport 0) (itemReport 2) = 3 / 2 := by
  apply le_antisymm
  · have hmem : gain (lotteryUtility sellLottery) (itemReport 0) (itemReport 1) +
        gain (lotteryUtility sellLottery) (itemReport 1) (itemReport 2) ∈
        SocialChoiceMonotonicity.pathCosts (gain (lotteryUtility sellLottery)) (itemReport 0)
          (itemReport 2) :=
      ⟨2, ![itemReport 0, itemReport 1, itemReport 2], rfl, rfl,
        by simp [Fin.sum_univ_two]⟩
    have h :=
      csInf_le (SocialChoiceMonotonicity.pathCosts_bddBelow isCyclicallyMonotone_sell _ _) hmem
    simp only [gain, utility_item] at h
    norm_num [sellProb] at h
    exact h
  · have h := itemPrice_implements.sub_le_price (itemReport 0) (itemReport 2)
    simpa [itemIndex_report, itemPrice] using h

/-! ## The infimum need not be attained

Types are natural numbers, the gross utility is `-slack w v`, so the gain of a step is its
slack. Leaving `0` for `n ≥ 2` costs `1 / n`, stepping from `n ≥ 2` to `1` is free, staying
put is free and every other step costs `1`. All slacks are nonnegative, so the rule is
cyclically monotone. The price of `1` anchored at `0` is `0`, but every walk from `0` to `1`
has a positive total: no walk attains the infimum. -/

private noncomputable def slack (w v : ℕ) : ℝ :=
  if w = v then 0 else if w = 0 ∧ 2 ≤ v then 1 / v else if 2 ≤ w ∧ v = 1 then 0 else 1

private noncomputable def slackUtility (v w : ℕ) : ℝ := -slack w v

private theorem slack_nonneg (w v : ℕ) : 0 ≤ slack w v := by
  unfold slack
  split_ifs <;> positivity

private theorem slack_zero_pos {v : ℕ} (hv : v ≠ 0) : 0 < slack 0 v := by
  unfold slack
  split_ifs with h₁ h₂ h₃
  · omega
  · exact one_div_pos.2 (by exact_mod_cast (show 0 < v by omega))
  · omega
  · norm_num

private theorem gain_slack (w v : ℕ) : gain slackUtility w v = slack w v := by
  unfold gain slackUtility
  rw [show slack v v = 0 by simp [slack]]
  ring

private theorem walkGain_slack_nonneg {n : ℕ} (c : Fin (n + 1) → ℕ) :
    0 ≤ walkGain slackUtility c :=
  Finset.sum_nonneg fun k _ ↦ by
    rw [gain_slack]
    exact slack_nonneg _ _

private theorem isCyclicallyMonotone_slack : IsCyclicallyMonotone slackUtility :=
  fun _ c _ ↦ walkGain_slack_nonneg c

private theorem walkGain_slack_pos : ∀ (n : ℕ) (c : Fin (n + 1) → ℕ), c 0 = 0 →
    c (Fin.last n) ≠ 0 → 0 < walkGain slackUtility c
  | 0, c, h₀, hl => absurd h₀ hl
  | n + 1, c, h₀, hl => by
    rw [← Fin.snoc_init_self c, walkGain_snoc]
    by_cases hz : Fin.init c (Fin.last n) = 0
    · have h₁ := walkGain_slack_nonneg (Fin.init c)
      have h₂ : 0 < gain slackUtility (Fin.init c (Fin.last n)) (c (Fin.last (n + 1))) := by
        rw [hz, gain_slack]
        exact slack_zero_pos hl
      linarith
    · have h₁ := walkGain_slack_pos n (Fin.init c) (by simpa [Fin.init] using h₀) hz
      have h₂ : 0 ≤ gain slackUtility (Fin.init c (Fin.last n)) (c (Fin.last (n + 1))) := by
        rw [gain_slack]
        exact slack_nonneg _ _
      linarith

-- The price of `1` anchored at `0` is zero.
example : price slackUtility 0 1 = 0 := by
  apply le_antisymm
  · by_contra h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (not_le.mp h)
    have hmem : slack 0 (n + 2) + slack (n + 2) 1 ∈
        SocialChoiceMonotonicity.pathCosts (gain slackUtility) 0 1 :=
      ⟨2, ![0, n + 2, 1], rfl, rfl, by simp [Fin.sum_univ_two, gain_slack]⟩
    have hle :=
      csInf_le (SocialChoiceMonotonicity.pathCosts_bddBelow isCyclicallyMonotone_slack 0 1) hmem
    have e₁ : slack 0 (n + 2) = 1 / ((n + 2 : ℕ) : ℝ) := by
      unfold slack
      split_ifs <;> first | contradiction | omega | rfl
    have e₂ : slack (n + 2) 1 = 0 := by
      unfold slack
      split_ifs <;> first | contradiction | omega | rfl
    have e₃ : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    rw [e₁, e₂, e₃] at hle
    unfold price at hn
    linarith
  · refine le_csInf (SocialChoiceMonotonicity.pathCosts_nonempty _ 0 1) ?_
    rintro _ ⟨n, c, -, -, rfl⟩
    exact walkGain_slack_nonneg c

-- The constructed price still implements the rule.
example : IsImplementedBy slackUtility (price slackUtility 0) :=
  isImplementedBy_price isCyclicallyMonotone_slack 0

-- Rochet's theorem on the infinite type set `ℕ`, from cyclic monotonicity alone.
example : ∃ p : ℕ → ℝ, IsImplementedBy slackUtility p :=
  (exists_isImplementedBy_iff_isCyclicallyMonotone slackUtility).2 isCyclicallyMonotone_slack

-- No walk from `0` to `1` attains it.
example : ∀ r ∈ SocialChoiceMonotonicity.pathCosts (gain slackUtility) 0 1, 0 < r := by
  rintro _ ⟨n, c, h₀, hl, rfl⟩
  exact walkGain_slack_pos n c h₀ (by rw [hl]; exact one_ne_zero)

end MathlibExtTest.GameTheory.MechanismDesign.RochetLottery
