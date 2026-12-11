/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.JumpBuyer
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.SlackInvariant

/-! # The per-buyer decrement on `(0, ū]` and the slack through the `k`-loop

`buyerPot_diminishCurve` (round 12) proves `Ψ̄(p) = Ψ(p) - ∆` only for `p ∈ [v, ū)`. The slack
invariant (33) of Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763) needs it on all of `(0, ū]`. This
file separates the three ranges:

* **interior** `[v, ū)`: `buyerPot_diminishCurve`;
* **below `v`** (`buyerPot_diminishCurve_low`): both potentials are constant,
  `ln (1 + λ)` and `ln (1 + λ̄)`, and `1 + λ̄ = e^{-∆} (1 + λ)`;
* **endpoint** `ū` (`buyerPot_diminishCurve_top`): an **equality**, for jump buyers too. It comes
  from left-continuity of the sale probability (`tendsto_sellQuantile_left`), which makes both
  potentials left-continuous at `ū` (`tendsto_buyerPot_left`); the selection `∆ ≤ Ψ` on `[v, ū)`
  then gives `∆ ≤ Ψ(ū)` (`le_buyerPot_of_forall_lt`), and the new sale probability at `ū` is the
  left limit of the closed form.

Above `ū` the decrement fails (the new potential is `0`, test `JQDiscreteContinuumStepLoop`); the
slack is carried only on `(1, ū]`, which is the range the next iteration uses.

* `buyerPot_diminishCurve_Ioc`: the decrement on `(0, ū]`.
* `slackAll_process`: inside an iteration, buyer `k`'s slack `R(γ_k) + Ψ_k(p) ≤ R(p) - δ*` on
  `[v, ū]` (the hypothesis `hslackAll` of `lemma20_E1_share`) from (33) and the decrements of the
  processed buyers.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds curveOfOdds OddsData)

variable {r : ℝ → ℝ}

/-! ### Left-continuity -/

/-- A quantile selling at every price in `(a, p)` sells at `p`. -/
theorem le_sellQuantile_of_forall_lt (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0) {a p m : ℝ} (hap : a < p) (hm1 : m ≤ 1)
    (h : ∀ p' ∈ Ioo a p, m ≤ sellQuantile r p') : m ≤ sellQuantile r p := by
  rcases le_or_gt m 0 with hm0 | hm0
  · exact hm0.trans (sellQuantile_mem hc hr0 p).1.1
  have hmem : ∀ p' ∈ Ioo a p, p' * m ≤ r m := fun p' hp' =>
    (mem_sellSet_of_le hr hr0 (sellQuantile_mem hc hr0 p') hm0 (h p' hp')).2
  refine le_csSup (bddAbove_sellSet p) ⟨⟨hm0.le, hm1⟩, ?_⟩
  by_contra hlt
  push Not at hlt
  have hrm : r m / m < p := by rw [div_lt_iff₀ hm0]; linarith
  obtain ⟨p', hp'⟩ : ∃ p', p' = (max (r m / m) a + p) / 2 := ⟨_, rfl⟩
  have hx1 := le_max_left (r m / m) a
  have hx2 := le_max_right (r m / m) a
  have hx3 := max_lt hrm hap
  have h1 := hmem p' ⟨by linarith, by linarith⟩
  have h2 : r m / m < p' := by linarith
  rw [div_lt_iff₀ hm0] at h2
  linarith

/-- **The sale probability is left-continuous.** -/
theorem tendsto_sellQuantile_left (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0) (p : ℝ) :
    Tendsto (sellQuantile r) (𝓝[<] p) (𝓝 (sellQuantile r p)) := by
  have hanti : Antitone (sellQuantile r) := fun x y hxy => sellQuantile_antitone hr0 hxy
  have ht := hanti.tendsto_nhdsLT p
  have hne : (sellQuantile r '' Iio p).Nonempty := ⟨_, p - 1, show p - 1 < p by linarith, rfl⟩
  have hbdd : BddBelow (sellQuantile r '' Iio p) :=
    ⟨0, by rintro _ ⟨x, -, rfl⟩; exact (sellQuantile_mem hc hr0 x).1.1⟩
  have heq : sInf (sellQuantile r '' Iio p) = sellQuantile r p := by
    apply le_antisymm
    · refine le_sellQuantile_of_forall_lt hr hc hr0 (show p - 1 < p by linarith) ?_
        fun p' hp' => csInf_le hbdd ⟨p', hp'.2, rfl⟩
      exact (csInf_le hbdd ⟨p - 1, show p - 1 < p by linarith, rfl⟩).trans
        (sellQuantile_mem hc hr0 _).1.2
    · exact le_csInf hne (by rintro _ ⟨x, hx, rfl⟩; exact sellQuantile_antitone hr0 (le_of_lt hx))
  rwa [heq] at ht

/-- **The potential is left-continuous** where the sale probability is below `1`. -/
theorem tendsto_buyerPot_left (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) {p : ℝ} (hp : 0 < p) (hs1 : sellQuantile r p < 1) :
    Tendsto (buyerPot r) (𝓝[<] p) (𝓝 (buyerPot r p)) := by
  have hs := tendsto_sellQuantile_left hr hc hr0 p
  have hid : Tendsto (fun x : ℝ => x) (𝓝[<] p) (𝓝 p) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun x => 1 - sellQuantile r x) (𝓝[<] p) (𝓝 (1 - sellQuantile r p)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] p) (𝓝 1)).sub hs
  have h2 : Tendsto (fun x => sellQuantile r x / (1 - sellQuantile r x)) (𝓝[<] p)
      (𝓝 (sellQuantile r p / (1 - sellQuantile r p))) := hs.div h1 (by linarith)
  have h3 : Tendsto (fun x => 1 + x * (sellQuantile r x / (1 - sellQuantile r x))) (𝓝[<] p)
      (𝓝 (1 + p * (sellQuantile r p / (1 - sellQuantile r p)))) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] p) (𝓝 1)).add (hid.mul h2)
  have hpos : 1 + p * (sellQuantile r p / (1 - sellQuantile r p)) ≠ 0 := by
    have : 0 ≤ p * (sellQuantile r p / (1 - sellQuantile r p)) :=
      mul_nonneg hp.le (div_nonneg (sellQuantile_mem hc hr0 p).1.1 (by linarith))
    exact (show (0 : ℝ) < 1 + p * (sellQuantile r p / (1 - sellQuantile r p)) by linarith).ne'
  have h4 : Tendsto (fun x => Real.log (1 + x * (sellQuantile r x / (1 - sellQuantile r x))))
      (𝓝[<] p) (𝓝 (Real.log (1 + p * (sellQuantile r p / (1 - sellQuantile r p))))) :=
    h3.log hpos
  have heq : ∀ x, Real.log (1 + x * (sellQuantile r x / (1 - sellQuantile r x))) =
      buyerPot r x := fun x => by simp only [buyerPot, pricingPotential, sub_sub_cancel]
  rw [← heq p]
  exact h4.congr heq

/-- A share below the potential on `(a, p)` is below the potential at `p`. -/
theorem le_buyerPot_of_forall_lt (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0) {p d a : ℝ} (hp : 0 < p)
    (hs1 : sellQuantile r p < 1) (hap : a < p) (h : ∀ q ∈ Ioo a p, d ≤ buyerPot r q) :
    d ≤ buyerPot r p :=
  ge_of_tendsto (tendsto_buyerPot_left hr hc hr0 hp hs1)
    (by filter_upwards [Ioo_mem_nhdsLT hap] with q hq using h q hq)

/-- For `r` concave and continuous on `[0, 1]` with `r(0) ≥ 0` and `0 < sellQuantile r p`,
`buyerPot r p = Real.log (1 + p / odds r p)`. -/
theorem buyerPot_eq_log_odds (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) {p : ℝ} (hs0 : 0 < sellQuantile r p) :
    buyerPot r p = Real.log (1 + p / odds r p) := by
  have hne := hs0.ne'
  have hs' : (1 : ℝ) / sellQuantile r p - 1 = (1 - sellQuantile r p) / sellQuantile r p := by
    field_simp
  simp only [buyerPot, pricingPotential, sub_sub_cancel]
  rw [OddsCurve.odds_eq hr hc hr0 hs0, hs', div_div_eq_mul_div,
    mul_div_assoc]

/-- The potential is nonnegative where the sale probability is below `1`. -/
theorem buyerPot_nonneg (hc : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0) {p : ℝ} (hp : 0 ≤ p)
    (hs1 : sellQuantile r p < 1) : 0 ≤ buyerPot r p :=
  pricingPotential_const_nonneg hp (by linarith) (by linarith [(sellQuantile_mem hc hr0 p).1.1])

/-- For any curve `r : ℝ → ℝ` and real `p`, `buyerPot r p = Real.log (1 + p * (1 - (1 -
sellQuantile r p)) / (1 - sellQuantile r p))`. -/
theorem buyerPot_eq' (r : ℝ → ℝ) (p : ℝ) :
    buyerPot r p = Real.log (1 + p * (1 - (1 - sellQuantile r p)) / (1 - sellQuantile r p)) := by
  simp only [buyerPot, pricingPotential, mul_div_assoc]

/-! ### The decrement on `(0, ū]` -/

section

variable {lam v U D : ℝ}
  (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
  (hv1 : 1 < v) (hvU : v < U) (hlam : 0 < lam)
  (hl : 0 < Real.exp (-D) * lam - (1 - Real.exp (-D)))
  (hF : ∀ p ∈ Ioo 0 U, (valueLaw r).real (Iio p) < 1)
  (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
  (hpot : ∀ p ∈ Ioo 0 U, 0 < Real.exp (-D) * p - (1 - Real.exp (-D)) * odds r p)
  (hD0 : 0 ≤ D) (hsv1 : sellQuantile r v < 1)
include hr hc hr0 hv1 hvU hlam hl hF hlin hpot hD0 hsv1

omit hsv1 in
/-- For `r` concave and continuous on `[0, 1]` with `r(0) = 0`, `1 < v < U`, `lam > 0`, `D ≥ 0`,
`exp (-D) * lam - (1 - exp (-D)) > 0`, `(valueLaw r).real (Iio p) < 1` on `(0, U)`, `odds r p =
p / lam` on `(0, v]`, `exp (-D) * p - (1 - exp (-D)) * odds r p > 0` on `(0, U)`, and `p ∈ (0,
v]`, `buyerPot (diminishCurve r D U) p = buyerPot r p - D`. -/
theorem buyerPot_diminishCurve_low {p : ℝ} (hp : p ∈ Ioc 0 v) :
    buyerPot (diminishCurve r D U) p = buyerPot r p - D := by
  have hv0 : 0 < v := by linarith
  have hr0le : 0 ≤ r 0 := hr0.ge
  have hOD := oddsData_diminish hr hc hr0 hv0 hvU hlam hl hF hlin hpot hD0
  have hp0 : 0 < p := hp.1
  have hpU : p < U := hp.2.trans_lt hvU
  -- the old buyer
  have hs0 : 0 < sellQuantile r p := by
    have h := hF p ⟨hp0, hpU⟩
    rw [valueLaw_real_Iio hr hc hr0le] at h
    linarith
  have hold : buyerPot r p = Real.log (1 + lam) := by
    rw [buyerPot_eq_log_odds hr hc hr0le hs0, hlin p hp, div_div_cancel₀ hp0.ne']
  -- the new buyer
  have hYb : JQTopAtom.topOdds (1 - Real.exp (-D)) (Real.exp (-D)) p (odds r p) =
      p / (Real.exp (-D) * lam - (1 - Real.exp (-D))) := by
    rw [hlin p hp]; exact topOdds_linear hp0 hlam hl
  have hsb : sellQuantile (diminishCurve r D U) p =
      1 / (1 + p / (Real.exp (-D) * lam - (1 - Real.exp (-D)))) := by
    rw [← hYb]; exact hOD.sellQuantile_curve ⟨hp0, hpU⟩
  have hYpos : 0 < p / (Real.exp (-D) * lam - (1 - Real.exp (-D))) := div_pos hp0 hl
  have hsb0 : 0 < sellQuantile (diminishCurve r D U) p := by
    rw [hsb]; exact div_pos one_pos (by linarith)
  have hnew : buyerPot (diminishCurve r D U) p =
      Real.log (1 + (Real.exp (-D) * lam - (1 - Real.exp (-D)))) := by
    unfold diminishCurve
    rw [buyerPot_eq_log_odds hOD.concaveOn_curve hOD.continuousOn_curve hOD.curve_zero.ge hsb0,
      odds_curveOfOdds hOD ⟨hp0, hpU⟩, hYb, div_div_cancel₀ hp0.ne']
  rw [hnew, hold]
  have h1 : 1 + (Real.exp (-D) * lam - (1 - Real.exp (-D))) = Real.exp (-D) * (1 + lam) := by ring
  rw [h1, Real.log_mul (Real.exp_pos _).ne' (show (0 : ℝ) < 1 + lam by linarith).ne',
    Real.log_exp]
  ring

/-- For `r` concave and continuous on `[0, 1]` with `r(0) = 0`, `1 < v < U`, `lam > 0`, `D ≥ 0`,
`exp (-D) * lam - (1 - exp (-D)) > 0`, `(valueLaw r).real (Iio p) < 1` on `(0, U)`, `odds r p =
p / lam` on `(0, v]`, `exp (-D) * p - (1 - exp (-D)) * odds r p > 0` on `(0, U)`, `sellQuantile
r v < 1`, and `D ≤ buyerPot r q` for all `q ∈ [v, U)`, `buyerPot (diminishCurve r D U) U =
buyerPot r U - D`. -/
theorem buyerPot_diminishCurve_top (hsel : ∀ q ∈ Ico v U, D ≤ buyerPot r q) :
    buyerPot (diminishCurve r D U) U = buyerPot r U - D := by
  have hv0 : 0 < v := by linarith
  have hr0le : 0 ≤ r 0 := hr0.ge
  have hOD := oddsData_diminish hr hc hr0 hv0 hvU hlam hl hF hlin hpot hD0
  have hU0 : 0 < U := hv0.trans hvU
  have hU1 : 1 < U := hv1.trans hvU
  have hsU1 : sellQuantile r U < 1 := (sellQuantile_antitone hr0le hvU.le).trans_lt hsv1
  have hsU0 : 0 ≤ sellQuantile r U := (sellQuantile_mem hc hr0le U).1.1
  have hF0 : 0 < 1 - sellQuantile r U := by linarith
  have hF1 : 1 - sellQuantile r U ≤ 1 := by linarith
  have hd0 : 0 < Real.exp (-D) := Real.exp_pos _
  have hd1 : Real.exp (-D) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  -- `∆ ≤ Ψ(ū)` by left-continuity
  have hDU : D ≤ buyerPot r U :=
    le_buyerPot_of_forall_lt hr hc hr0le hU0 hsU1 hvU fun q hq => hsel q ⟨hq.1.le, hq.2⟩
  -- the new sale probability at `ū` is the left limit of the closed form
  have hlimb : Tendsto (sellQuantile (diminishCurve r D U)) (𝓝[<] U)
      (𝓝 (sellQuantile (diminishCurve r D U) U)) :=
    tendsto_sellQuantile_left hOD.concaveOn_curve hOD.continuousOn_curve hOD.curve_zero.ge U
  have hs := tendsto_sellQuantile_left hr hc hr0le U
  have hid : Tendsto (fun x : ℝ => x) (𝓝[<] U) (𝓝 U) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hFt : Tendsto (fun x => 1 - sellQuantile r x) (𝓝[<] U) (𝓝 (1 - sellQuantile r U)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] U) (𝓝 1)).sub hs
  have hc1 : Tendsto (fun _ : ℝ => Real.exp (-D)) (𝓝[<] U) (𝓝 (Real.exp (-D))) :=
    tendsto_const_nhds
  have hc2 : Tendsto (fun _ : ℝ => 1 - Real.exp (-D)) (𝓝[<] U) (𝓝 (1 - Real.exp (-D))) :=
    tendsto_const_nhds
  have hc3 : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[<] U) (𝓝 1) := tendsto_const_nhds
  have hden : U * Real.exp (-D) + (U - 1) * (1 - sellQuantile r U) * (1 - Real.exp (-D)) ≠ 0 := by
    have h1 : 0 ≤ (U - 1) * (1 - sellQuantile r U) * (1 - Real.exp (-D)) :=
      mul_nonneg (mul_nonneg (by linarith) hF0.le) (by linarith)
    have h2 : 0 < U * Real.exp (-D) := mul_pos hU0 hd0
    exact (show (0 : ℝ) < U * Real.exp (-D) +
      (U - 1) * (1 - sellQuantile r U) * (1 - Real.exp (-D)) by linarith).ne'
  have hform : Tendsto (fun x => 1 - x * (1 - sellQuantile r x) / (x * Real.exp (-D) +
      (x - 1) * (1 - sellQuantile r x) * (1 - Real.exp (-D)))) (𝓝[<] U)
      (𝓝 (1 - U * (1 - sellQuantile r U) / (U * Real.exp (-D) +
        (U - 1) * (1 - sellQuantile r U) * (1 - Real.exp (-D))))) :=
    hc3.sub ((hid.mul hFt).div ((hid.mul hc1).add (((hid.sub hc3).mul hFt).mul hc2)) hden)
  have hev : (fun x => 1 - x * (1 - sellQuantile r x) / (x * Real.exp (-D) +
      (x - 1) * (1 - sellQuantile r x) * (1 - Real.exp (-D)))) =ᶠ[𝓝[<] U]
      sellQuantile (diminishCurve r D U) := by
    filter_upwards [Ioo_mem_nhdsLT hvU] with x hx
    exact (sellQuantile_diminishCurve hr hc hr0 hv0 hvU hlam hl hF hlin hpot hD0 hsv1
      ⟨hx.1.le, hx.2⟩).symm
  have hsb : sellQuantile (diminishCurve r D U) U = 1 - U * (1 - sellQuantile r U) /
      (U * Real.exp (-D) + (U - 1) * (1 - sellQuantile r U) * (1 - Real.exp (-D))) :=
    tendsto_nhds_unique hlimb (hform.congr' hev)
  rw [buyerPot, hsb, sub_sub_cancel]
  exact pricingPotential_sub_of_le (F := fun _ => 1 - sellQuantile r U) hU0 hF0 hF1 hDU rfl

/-- For `r` concave and continuous on `[0, 1]` with `r(0) = 0`, `1 < v < U`, `lam > 0`, `D ≥ 0`,
`exp (-D) * lam - (1 - exp (-D)) > 0`, `(valueLaw r).real (Iio p) < 1` on `(0, U)`, `odds r p =
p / lam` on `(0, v]`, `exp (-D) * p - (1 - exp (-D)) * odds r p > 0` on `(0, U)`, `sellQuantile
r v < 1`, and `D ≤ buyerPot r q` for all `q ∈ [v, U)`, every `p ∈ (0, U]` satisfies `buyerPot
(diminishCurve r D U) p = buyerPot r p - D`. -/
theorem buyerPot_diminishCurve_Ioc (hsel : ∀ q ∈ Ico v U, D ≤ buyerPot r q) {p : ℝ}
    (hp : p ∈ Ioc 0 U) : buyerPot (diminishCurve r D U) p = buyerPot r p - D := by
  rcases le_or_gt p v with hpv | hpv
  · exact buyerPot_diminishCurve_low hr hc hr0 hv1 hvU hlam hl hF hlin hpot hD0 ⟨hp.1, hpv⟩
  rcases lt_or_eq_of_le hp.2 with hpU | hpU
  · exact buyerPot_diminishCurve hr hc hr0 (by linarith) hvU hlam hl hF hlin hpot hD0 hsv1
      ⟨hpv.le, hpU⟩ (hsel p ⟨hpv.le, hpU⟩)
  · rw [hpU]
    exact buyerPot_diminishCurve_top hr hc hr0 hv1 hvU hlam hl hF hlin hpot hD0 hsv1 hsel

end

/-! ### The slack inside an iteration -/

/-- For disjoint finite sets `A, B`, `k ∈ B`, curves `rr i, rb i`, shares `d i`, and reals `Rγ,
Rγk, δ, v, ub`: if on `[v, ub]` every `i ∈ A` has `buyerPot (rb i) p = buyerPot (rr i) p - d i`
and `0 ≤ buyerPot (rb i) p`, every `i ∈ B` has `0 ≤ buyerPot (rr i) p`, `Rγk = Rγ + ∑ i ∈ A, d
i`, and `Rγ + ∑ i ∈ A ∪ B, buyerPot (rr i) p ≤ R p - δ`, then for every `p ∈ [v, ub]`, `Rγk +
log (1 + p * (1 - (1 - sellQuantile (rr k) p)) / (1 - sellQuantile (rr k) p)) ≤ R p - δ`. -/
theorem slackAll_process {ι : Type*} [DecidableEq ι] {A B : Finset ι} {k : ι} (hk : k ∈ B)
    (hAB : Disjoint A B) {rr rb : ι → ℝ → ℝ} {d : ι → ℝ} {Rγ Rγk δ v ub : ℝ}
    (hdim : ∀ i ∈ A, ∀ p ∈ Icc v ub, buyerPot (rb i) p = buyerPot (rr i) p - d i)
    (hnnb : ∀ i ∈ A, ∀ p ∈ Icc v ub, 0 ≤ buyerPot (rb i) p)
    (hnn : ∀ i ∈ B, ∀ p ∈ Icc v ub, 0 ≤ buyerPot (rr i) p)
    (hRk : Rγk = Rγ + ∑ i ∈ A, d i)
    (h33 : ∀ p ∈ Icc v ub, Rγ + ∑ i ∈ A ∪ B, buyerPot (rr i) p ≤ R p - δ) :
    ∀ p ∈ Icc v ub, Rγk + Real.log (1 + p * (1 - (1 - sellQuantile (rr k) p)) /
      (1 - sellQuantile (rr k) p)) ≤ R p - δ := by
  intro p hp
  rw [← buyerPot_eq']
  exact (slack_hybrid hk hAB (Ψ := fun i => buyerPot (rr i) p)
    (Ψb := fun i => buyerPot (rb i) p) (fun i hi => hdim i hi p hp) (fun i hi => hnnb i hi p hp)
    (fun i hi => hnn i hi p hp) hRk (h33 p hp)).2

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
