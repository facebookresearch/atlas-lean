/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.PreprocessChord
public import MathlibExt.GameTheory.MechanismDesign.OddsCurve.Forward

/-! # The preprocessed tail chord as the linear odds segment of the dilated buyer

`PreprocessChord` tailors the dilated buyer `r* = dilateCurve r c u a` at the cutoff
`a = virtualQuantile r c`: on quantiles `[a, 1]` it is the chord `K (1 - q)` with
`K = r*(a)/(1 - a)`. In price coordinates this is the normalized segment that DIMINISH needs
(`diminishBuyer_data`, hypothesis `hlin`): with monopoly price `v* = r*(a)/a`,

* `sellQuantile_dilateCurve_segment`: `Pr[value ≥ p] = K/(K + p)` for `p ∈ (0, v*]`;
* `odds_dilateCurve_segment`: the odds are `p/K` on `(0, v*]`;
* `sellQuantile_dilateCurve_cutoff`: the monopoly quantile is `Pr[value ≥ v*] = a`;
* `dilateCurve_strict_monopoly`: `v*` strictly beats every higher price that still sells
  (hypothesis `hrev` of `diminishBuyer_data`).

Together with `one_le_rightSlope_dilateCurve` ((C1) on `(0, a)`) these are the old-buyer hypotheses
of `diminishBuyer_data` for the dilated buyer, except the DIMINISH-step data (`ū`, `∆`, the
potential bound).
-/

@[expose] public section

open Real Set

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw

variable {r : ℝ → ℝ} {c u : ℝ}

/-- For `c > 0`, `r` concave on `[0, 1]` with `r(1) ≥ 0`, `u ≥ 0`, `0 ≤ a < 1`, and `q ∈ [a,
1]`, `dilateCurve r c u a q = dilateCurve r c u a a * (1 - q) / (1 - a)`. -/
theorem dilateCurve_eq_chord (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r) (hr1 : 0 ≤ r 1)
    (hu : 0 ≤ u) {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (haq : a ≤ q) (hq1 : q ≤ 1) :
    dilateCurve r c u a q = dilateCurve r c u a a * (1 - q) / (1 - a) := by
  have hcap := concaveOn_capCurve (u := u) hc hr
  have hcap1 := capCurve_one_nonneg hc hr1 hu
  change tailor (capCurve r c u) a q = tailor (capCurve r c u) a a * (1 - q) / (1 - a)
  rw [tailor_eq_of_ge hcap hcap1 ha0 ha1 haq hq1, tailor_eq_of_le hcap hcap1 ha1 ha0 le_rfl, chord]

variable (r c u) in
/-- The coefficient of the tail chord: `K = r*(a) / (1 - a)`, where `a = virtualQuantile r c`
and `r* = dilateCurve r c u a`. -/
noncomputable def segK : ℝ :=
  dilateCurve r c u (virtualQuantile r c) (virtualQuantile r c) / (1 - virtualQuantile r c)

variable (r c u) in
/-- The cutoff price `v* = r*(a) / a`, where `a = virtualQuantile r c` and `r* = dilateCurve r c
u a`. -/
noncomputable def segV : ℝ :=
  dilateCurve r c u (virtualQuantile r c) (virtualQuantile r c) / virtualQuantile r c

section

variable (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r) (hcr : ContinuousOn r (Icc 0 1))
  (hr0 : 0 ≤ r 0) (hr1 : 0 ≤ r 1) (hu : 1 ≤ u) (ha0 : 0 < virtualQuantile r c)
  (ha1 : virtualQuantile r c < 1)
  (hpos : 0 < dilateCurve r c u (virtualQuantile r c) (virtualQuantile r c))
include hc hr hcr hr0 hr1 hu ha0 ha1 hpos

omit hcr hr0 in
/-- **Selling quantile on the linear-tail price range.** Let `c > 0`, `r` be concave on `[0, 1]`
with `r(1) ≥ 0`, `u ≥ 1`, `a = virtualQuantile r c ∈ (0, 1)`, and `r*(a) > 0` where `r* =
dilateCurve r c u a`, `K = segK r c u = r*(a) / (1 - a)`, and `v* = segV r c u = r*(a) / a`.
Then for every `p ∈ (0, v*]`, `sellQuantile r* p = K / (K + p)`. -/
theorem sellQuantile_dilateCurve_segment {p : ℝ} (hp : p ∈ Ioc 0 (segV r c u)) :
    sellQuantile (dilateCurve r c u (virtualQuantile r c)) p = segK r c u / (segK r c u + p) := by
  unfold segK segV at *
  generalize virtualQuantile r c = a at *
  set R := dilateCurve r c u a a with hR
  have hK : 0 < R / (1 - a) := div_pos hpos (by linarith)
  have hKp : 0 < R / (1 - a) + p := by linarith [hp.1]
  have hs01 : R / (1 - a) / (R / (1 - a) + p) < 1 := by rw [div_lt_one hKp]; linarith [hp.1]
  have hs0a : a ≤ R / (1 - a) / (R / (1 - a) + p) := by
    have hpv := hp.2
    rw [le_div_iff₀ ha0] at hpv
    rw [le_div_iff₀ hKp]
    have e : R / (1 - a) * (1 - a) = R := div_mul_cancel₀ _ (by linarith)
    nlinarith
  have hchord : ∀ q, a ≤ q → q ≤ 1 → dilateCurve r c u a q = R / (1 - a) * (1 - q) :=
    fun q h1 h2 => by
      rw [dilateCurve_eq_chord hc hr hr1 (by linarith) ha0.le ha1 h1 h2]; ring
  generalize R / (1 - a) = K at *
  have hs0mem : K / (K + p) ∈ sellSet (dilateCurve r c u a) p := by
    refine ⟨⟨by positivity, hs01.le⟩, ?_⟩
    rw [hchord _ hs0a hs01.le]
    apply le_of_eq
    field_simp
    ring
  apply le_antisymm _ (le_csSup (bddAbove_sellSet p) hs0mem)
  refine csSup_le ⟨_, hs0mem⟩ fun q hq => ?_
  by_contra hlt
  push Not at hlt
  have h1 := hq.2
  rw [hchord q (hs0a.trans hlt.le) hq.1.2] at h1
  have : K < q * (K + p) := by rwa [div_lt_iff₀ hKp] at hlt
  nlinarith

/-- **Linear odds segment of the dilated buyer.** Under the hypotheses of
`sellQuantile_dilateCurve_segment` together with `ContinuousOn r (Icc 0 1)` and `0 ≤ r 0`, for
every `p ∈ (0, v*]` (where `v* = segV r c u` and `K = segK r c u`), `OddsCurve.odds (dilateCurve
r c u (virtualQuantile r c)) p = p / K`. -/
theorem odds_dilateCurve_segment {p : ℝ} (hp : p ∈ Ioc 0 (segV r c u)) :
    OddsCurve.odds (dilateCurve r c u (virtualQuantile r c)) p = p / segK r c u := by
  have hK : 0 < segK r c u := div_pos hpos (by linarith)
  have hs := sellQuantile_dilateCurve_segment hc hr hr1 hu ha0 ha1 hpos hp
  have hdil0 : 0 ≤ dilateCurve r c u (virtualQuantile r c) 0 :=
    (dilateCurve_zero hc hr hr0 hr1 (by linarith) (virtualQuantile_nonneg c) ha1).ge
  rw [OddsCurve.odds_eq (concaveOn_dilateCurve hc hr) (continuousOn_dilateCurve hcr) hdil0
    (by rw [hs]; exact div_pos hK (by linarith [hp.1])), hs]
  field_simp
  ring

omit hcr hr0 in
/-- **Selling quantile at the cutoff price.** Let `c > 0`, `r` be concave on `[0, 1]` with `r(1)
≥ 0`, `u ≥ 1`, `a = virtualQuantile r c ∈ (0, 1)`, and `r*(a) > 0` where `r* = dilateCurve r c u
a` and `v* = segV r c u = r*(a) / a`. Then `sellQuantile r* v* = a`. -/
theorem sellQuantile_dilateCurve_cutoff :
    sellQuantile (dilateCurve r c u (virtualQuantile r c)) (segV r c u) = virtualQuantile r c := by
  have hv : 0 < segV r c u := div_pos hpos ha0
  rw [sellQuantile_dilateCurve_segment hc hr hr1 hu ha0 ha1 hpos ⟨hv, le_rfl⟩]
  simp only [segK, segV]
  have h1 : (1 : ℝ) - virtualQuantile r c ≠ 0 := by linarith
  field_simp
  ring

/-- **Strict monopoly revenue comparison above `v*`.** Under the curve hypotheses of
`odds_dilateCurve_segment`, for every `p > v* = segV r c u` with `0 < sellQuantile r* p` (where
`r* = dilateCurve r c u (virtualQuantile r c)` and `K = segK r c u`), `p / (1 + OddsCurve.odds
r* p) < v* / (1 + v* / K)`. -/
theorem dilateCurve_strict_monopoly {p : ℝ} (hp : segV r c u < p)
    (hs : 0 < sellQuantile (dilateCurve r c u (virtualQuantile r c)) p) :
    p / (1 + OddsCurve.odds (dilateCurve r c u (virtualQuantile r c)) p) <
      segV r c u / (1 + segV r c u / segK r c u) := by
  set a := virtualQuantile r c with ha
  set rs := dilateCurve r c u a with hrs
  have hK : 0 < segK r c u := div_pos hpos (by linarith)
  have hv : 0 < segV r c u := div_pos hpos ha0
  have hdil0 : 0 ≤ rs 0 := (dilateCurve_zero hc hr hr0 hr1 (by linarith) ha0.le ha1).ge
  have hconc : ConcaveOn ℝ (Icc 0 1) rs := concaveOn_dilateCurve hc hr
  have hcont : ContinuousOn rs (Icc 0 1) := continuousOn_dilateCurve hcr
  set s := sellQuantile rs p
  have hsa : s ≤ a := by
    have := sellQuantile_antitone (r := rs) hdil0 hp.le
    rwa [sellQuantile_dilateCurve_cutoff hc hr hr1 hu ha0 ha1 hpos] at this
  have hs1 : s < 1 := hsa.trans_lt ha1
  have hps : p * s = rs s := mul_sellQuantile_eq hcont hdil0 hs1
  -- left side is the revenue `p s`
  have hlhs : p / (1 + OddsCurve.odds rs p) = p * s := by
    rw [OddsCurve.odds_eq hconc hcont hdil0 hs,
      show (1 : ℝ) + (1 / s - 1) = 1 / s by ring, div_div_eq_mul_div, div_one]
  -- right side is the maximal revenue `r*(a)`
  have hrhs : segV r c u / (1 + segV r c u / segK r c u) = rs a := by
    simp only [segK, segV, ← ha, ← hrs]
    have h1 : (1 : ℝ) - a ≠ 0 := by linarith
    field_simp
    ring
  rw [hlhs, hrhs, hps]
  rcases lt_or_eq_of_le hsa with hlt | heq
  · have hm := monotoneOn_capCurve_sub_id (u := u) hc hr hcr hu ha0 ⟨hs.le, hlt.le⟩
      ⟨ha0.le, le_rfl⟩ hlt.le
    simp only at hm
    rw [← dilateCurve_eq_capCurve hc hr hr1 (by linarith) ha1 hs.le hlt.le,
      ← dilateCurve_eq_capCurve hc hr hr1 (by linarith) ha1 ha0.le le_rfl] at hm
    linarith
  · exfalso
    rw [heq] at hps
    have : p * a = segV r c u * a := by
      rw [hps]; simp only [segV, ← ha, ← hrs]; field_simp
    have := mul_right_cancel₀ ha0.ne' this
    linarith

end

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
