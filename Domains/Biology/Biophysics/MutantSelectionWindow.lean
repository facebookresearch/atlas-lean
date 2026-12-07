/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.Pharmacodynamics
public import MathlibExt.Analysis.ODE.ConstantInputRelaxation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mutant selection window and wild-type growth window

In the pharmacodynamic model of drug resistance of Rosenbloom, Hill, Rabi, Siliciano and Nowak,
the basic reproductive ratio of the wild-type virus at drug concentration `D ≥ 0` is the Hill
dose–response curve `R₀ D = R00 / (1 + (D / IC50) ^ m)`, and that of a single-point resistant
mutant is `R₀' D = R00 * (1 - s) / (1 + (D / (ρ * IC50)) ^ (m * (1 + σ)))`, with `R00 > 1`,
`IC50 > 0`, `m > 0`, `0 < s < 1`, `ρ > 1` and `-1 < σ ≤ 0`. Both curves are the
baseline-plus-increment response `response` with a negative increment. A strain grows when its
ratio exceeds `1`, and the fitter strain outcompetes the other: the wild-type growth window is
where `R₀ > 1`, and the mutant selection window is where `R₀ < R₀'` and `R₀' > 1`.

`selection_ranges` describes the windows. The mutant is fitter exactly above a crossing
concentration, or nowhere. The wild-type growth window is `Set.Ico 0 Dwt`. If the mutant selection
window is nonempty, it is `Set.Ioo Dx Dmut` with `Dx < Dwt < Dmut`, so that the nonnegative
concentrations fall into four ranges: both strains suppressed, the mutant selection window only,
both windows, and the wild-type growth window only. Under first-order elimination after a dose
above the wild type's threshold, a shorter half-life strictly shortens the time spent in a nonempty
mutant selection window and strictly hastens entry into the wild-type growth window.
`window_boundaries_and_times` gives the closed forms of the thresholds, of the crossing and of
these times for an unchanged slope (`σ = 0`).

The key step is a single-crossing property, `wildTypeR0_lt_mutantR0_of_le`: once the mutant is at
least as fit as the wild type, it is strictly fitter at every higher concentration. Clearing
denominators turns `R₀ D < R₀' D` into `0 < φ D` for a function `φ` such that
`φ D / D ^ (m * (1 + σ))` is strictly increasing in `D > 0`, because `σ ≤ 0` and `s > 0`.

## References

* D. I. S. Rosenbloom, A. L. Hill, S. A. Rabi, R. F. Siliciano and M. A. Nowak, "Antiretroviral
  dynamics determines HIV evolution and predicts therapy outcome", Nat. Med. 18 (2012),
  1378–1385: Results ("Defining the mutant selection window", Equations 1–2 and Figure 1; "The
  MSW explains therapy outcome patterns") and Methods ("Pharmacokinetics, pharmacodynamics, and
  the mutant selection window").
-/

@[expose] public section

open Set Real MeasureTheory MathlibExt.Biology.Biophysics.Pharmacodynamics
open MathlibExt.Biology.Biophysics.CompartmentKinetics (amount halfLife amount_bolus)

namespace Domains.Biology.Biophysics.MutantSelectionWindow

-- The basic reproductive ratio of the wild type at drug concentration `D`: the decreasing Hill
-- curve with drug-free fitness `R00`, half-inhibitory concentration `IC50` and slope `m`, as the
-- baseline-plus-increment response with baseline `R00` and increment `-R00`. For `IC50 > 0` and
-- `D ≥ 0` it is `R00 / (1 + (D / IC50) ^ m)` (`wildTypeR0_eq`).
noncomputable def wildTypeR0 (R00 IC50 m D : ℝ) : ℝ :=
  response R00 (-R00) IC50 m D

-- The basic reproductive ratio of a single-point resistant mutant with fitness cost `s`, fold
-- change `ρ` in `IC50` and fractional change `σ` in slope: the same curve with drug-free fitness
-- `R00 * (1 - s)`, half-inhibitory concentration `ρ * IC50` and slope `m * (1 + σ)`.
noncomputable def mutantR0 (R00 IC50 m s ρ σ D : ℝ) : ℝ :=
  wildTypeR0 (R00 * (1 - s)) (ρ * IC50) (m * (1 + σ)) D

/-- **Wild-type growth window.** For drug-free fitness `R00`, half-inhibitory concentration
`IC50` and slope `m`, the drug concentrations `D ≥ 0` at which the wild type grows,
`1 < wildTypeR0 R00 IC50 m D`. Here `wildTypeR0 R00 IC50 m D = response R00 (-R00) IC50 m D`,
that is `R00 - R00 * (D ^ m / (IC50 ^ m + D ^ m))`, is the basic reproductive ratio of the wild
type: the baseline-plus-increment Hill response with baseline `R00` and increment `-R00`, with
real powers (`0 ^ t = 0` for `t ≠ 0`, `x ^ 0 = 1`, `x ^ t = |x| ^ t * cos (π t)` for `x < 0`) and
`x / 0 = 0`. The model takes `R00 > 1`, `IC50 > 0` and `m > 0`.

Source: D. I. S. Rosenbloom, A. L. Hill, S. A. Rabi, R. F. Siliciano and M. A. Nowak, Nat. Med.
18 (2012), 1378–1385, Results ("Defining the mutant selection window"), Equation 1. -/
def wildTypeGrowthWindow (R00 IC50 m : ℝ) : Set ℝ :=
  {D | 0 ≤ D ∧ 1 < wildTypeR0 R00 IC50 m D}

/-- **Mutant selection window.** For the wild-type parameters `R00`, `IC50` and `m`, and a
single-point resistant mutant with fitness cost `s`, fold change `ρ` in `IC50` and fractional
change `σ` in slope, the drug concentrations `D ≥ 0` at which the mutant is fitter than the wild
type and grows: `wildTypeR0 R00 IC50 m D < mutantR0 R00 IC50 m s ρ σ D` and
`1 < mutantR0 R00 IC50 m s ρ σ D`. Here `wildTypeR0 R00 IC50 m D = response R00 (-R00) IC50 m D`,
that is `R00 - R00 * (D ^ m / (IC50 ^ m + D ^ m))`, is the basic reproductive ratio of the wild
type, and `mutantR0 R00 IC50 m s ρ σ D = wildTypeR0 (R00 * (1 - s)) (ρ * IC50) (m * (1 + σ)) D`
that of the mutant, with real powers (`0 ^ t = 0` for `t ≠ 0`, `x ^ 0 = 1`,
`x ^ t = |x| ^ t * cos (π t)` for `x < 0`) and `x / 0 = 0`. The model takes `R00 > 1`, `IC50 > 0`,
`m > 0`, `0 < s < 1`, `ρ > 1` and `-1 < σ ≤ 0`.

Source: D. I. S. Rosenbloom, A. L. Hill, S. A. Rabi, R. F. Siliciano and M. A. Nowak, Nat. Med.
18 (2012), 1378–1385, Results ("Defining the mutant selection window"), Equations 1–2. -/
def mutantSelectionWindow (R00 IC50 m s ρ σ : ℝ) : Set ℝ :=
  {D | 0 ≤ D ∧ wildTypeR0 R00 IC50 m D < mutantR0 R00 IC50 m s ρ σ D ∧
    1 < mutantR0 R00 IC50 m s ρ σ D}

/-! ### The decreasing Hill curve -/

section Curve

variable {A K h D : ℝ}

private theorem wildTypeR0_eq_neg_response (A K h D : ℝ) :
    wildTypeR0 A K h D = -response (-A) A K h D := by
  rw [wildTypeR0, response_eq, response_eq]
  ring

theorem wildTypeR0_eq_mul_div (hK : 0 < K) (hD : 0 ≤ D) :
    wildTypeR0 A K h D = A * K ^ h / (K ^ h + D ^ h) := by
  have hKh : 0 < K ^ h := rpow_pos_of_pos hK h
  have hden : K ^ h + D ^ h ≠ 0 := (add_pos_of_pos_of_nonneg hKh (rpow_nonneg hD h)).ne'
  rw [wildTypeR0, response_eq, eq_div_iff hden]
  field_simp
  ring

theorem wildTypeR0_eq (hK : 0 < K) (hD : 0 ≤ D) :
    wildTypeR0 A K h D = A / (1 + (D / K) ^ h) := by
  have hKh : 0 < K ^ h := rpow_pos_of_pos hK h
  rw [wildTypeR0_eq_mul_div hK hD, div_rpow hD hK.le, one_add_div hKh.ne', div_div_eq_mul_div]

theorem wildTypeR0_zero (hh : 0 < h) : wildTypeR0 A K h 0 = A := by
  rw [wildTypeR0, response_eq, zero_rpow hh.ne']
  simp

theorem wildTypeR0_strictAntiOn (hA : 0 < A) (hK : 0 < K) (hh : 0 < h) :
    StrictAntiOn (wildTypeR0 A K h) (Ici 0) := by
  intro a ha b hb hab
  have hlt := response_strictMonoOn (E0 := 0) hK hh hA ha hb hab
  rw [response_eq, response_eq] at hlt
  rw [wildTypeR0, wildTypeR0, response_eq, response_eq, neg_mul, neg_mul]
  linarith

theorem wildTypeR0_le (hA : 0 < A) (hK : 0 < K) (hh : 0 < h) (hD : 0 ≤ D) :
    wildTypeR0 A K h D ≤ A := by
  have h0 := (wildTypeR0_strictAntiOn hA hK hh).antitoneOn self_mem_Ici hD hD
  rwa [wildTypeR0_zero hh] at h0

theorem wildTypeR0_threshold (hA : 1 < A) (hK : 0 < K) (hh : 0 < h) :
    wildTypeR0 A K h (K * (A - 1) ^ (1 / h)) = 1 := by
  have hinv : inverseConcentration (-A) A K h (-1) = K * (A - 1) ^ (1 / h) := by
    rw [inverseConcentration]
    congr 2
    ring
  rw [wildTypeR0_eq_neg_response, ← hinv,
    response_inverseConcentration hK hh (by linarith) (by linarith) (by linarith), neg_neg]

theorem one_lt_wildTypeR0_iff (hA : 1 < A) (hK : 0 < K) (hh : 0 < h) (hD : 0 ≤ D) :
    1 < wildTypeR0 A K h D ↔ D < K * (A - 1) ^ (1 / h) := by
  have hc : (0 : ℝ) ≤ K * (A - 1) ^ (1 / h) := mul_nonneg hK.le (rpow_nonneg (by linarith) _)
  have hanti := wildTypeR0_strictAntiOn (A := A) (by linarith) hK hh
  rw [← hanti.lt_iff_gt hc hD, wildTypeR0_threshold hA hK hh]

theorem continuousOn_wildTypeR0 (hK : 0 < K) (hh : 0 < h) :
    ContinuousOn (wildTypeR0 A K h) (Ici 0) := by
  have hc : Continuous fun D : ℝ => D ^ h := continuous_rpow_const hh.le
  have hKh : 0 < K ^ h := rpow_pos_of_pos hK h
  have hf : ContinuousOn (fun D : ℝ => A + -A * (D ^ h / (K ^ h + D ^ h))) (Ici 0) :=
    continuousOn_const.add (continuousOn_const.mul (hc.continuousOn.div
      (continuousOn_const.add hc.continuousOn)
      fun D hD => (add_pos_of_pos_of_nonneg hKh (rpow_nonneg hD h)).ne'))
  exact hf.congr fun D _ => by rw [wildTypeR0, response_eq]

end Curve

/-! ### Comparing the two strains -/

section Model

variable {R00 IC50 m s ρ σ D : ℝ}

theorem mutantR0_eq (R00 IC50 m s ρ σ D : ℝ) :
    mutantR0 R00 IC50 m s ρ σ D = wildTypeR0 (R00 * (1 - s)) (ρ * IC50) (m * (1 + σ)) D := rfl

-- The fitness comparison of the two strains with the denominators cleared.
private theorem cross_iff (hIC50 : 0 < IC50) (hρ : 0 < ρ) (hD : 0 ≤ D) :
    (wildTypeR0 R00 IC50 m D < mutantR0 R00 IC50 m s ρ σ D ↔
      R00 * IC50 ^ m * ((ρ * IC50) ^ (m * (1 + σ)) + D ^ (m * (1 + σ))) <
        R00 * (1 - s) * (ρ * IC50) ^ (m * (1 + σ)) * (IC50 ^ m + D ^ m)) ∧
    (wildTypeR0 R00 IC50 m D ≤ mutantR0 R00 IC50 m s ρ σ D ↔
      R00 * IC50 ^ m * ((ρ * IC50) ^ (m * (1 + σ)) + D ^ (m * (1 + σ))) ≤
        R00 * (1 - s) * (ρ * IC50) ^ (m * (1 + σ)) * (IC50 ^ m + D ^ m)) := by
  have hK' : 0 < ρ * IC50 := mul_pos hρ hIC50
  have h1 := add_pos_of_pos_of_nonneg (rpow_pos_of_pos hIC50 m) (rpow_nonneg hD m)
  have h2 := add_pos_of_pos_of_nonneg (rpow_pos_of_pos hK' (m * (1 + σ)))
    (rpow_nonneg hD (m * (1 + σ)))
  rw [mutantR0_eq, wildTypeR0_eq_mul_div hIC50 hD, wildTypeR0_eq_mul_div hK' hD]
  exact ⟨div_lt_div_iff₀ h1 h2, div_le_div_iff₀ h1 h2⟩

-- The single-crossing step, with `a = IC50 ^ m`, `b = (ρ * IC50) ^ n`, `B = R00 * (1 - s)`.
private theorem cross_step {A B a b m n D₁ D₂ : ℝ} (hBA : B < A) (hB : 0 < B) (ha : 0 < a)
    (hb : 0 < b) (hn : 0 < n) (hnm : n ≤ m) (hD₁ : 0 < D₁) (hD : D₁ < D₂)
    (h₁ : A * a * (b + D₁ ^ n) ≤ B * b * (a + D₁ ^ m)) :
    A * a * (b + D₂ ^ n) < B * b * (a + D₂ ^ m) := by
  have hD₂ : 0 < D₂ := hD₁.trans hD
  have e₁ : D₁ ^ m = D₁ ^ n * D₁ ^ (m - n) := by rw [← rpow_add hD₁]; ring_nf
  have e₂ : D₂ ^ m = D₂ ^ n * D₂ ^ (m - n) := by rw [← rpow_add hD₂]; ring_nf
  have p₁ : 0 < D₁ ^ n := rpow_pos_of_pos hD₁ n
  have hp : D₁ ^ n < D₂ ^ n := rpow_lt_rpow hD₁.le hD hn
  have hq : D₁ ^ (m - n) ≤ D₂ ^ (m - n) := rpow_le_rpow hD₁.le hD.le (by linarith)
  rw [e₁] at h₁
  rw [e₂]
  generalize D₁ ^ n = p₁' at *
  generalize D₂ ^ n = p₂' at *
  generalize D₁ ^ (m - n) = q₁ at *
  generalize D₂ ^ (m - n) = q₂ at *
  have k₁ : 0 < (A - B) * a * b * (p₂' - p₁') := by
    have := sub_pos.mpr hp; have := sub_pos.mpr hBA; positivity
  have k₂ : 0 ≤ B * b * p₁' * p₂' * (q₂ - q₁) := by
    have := sub_nonneg.mpr hq; have : 0 < p₂' := p₁.trans hp; positivity
  have k₃ : 0 ≤ (B * b * (a + p₁' * q₁) - A * a * (b + p₁')) * p₂' := by
    have := sub_nonneg.mpr h₁; have : 0 < p₂' := p₁.trans hp; positivity
  have hid : (B * b * (a + p₂' * q₂) - A * a * (b + p₂')) * p₁' =
      (B * b * (a + p₁' * q₁) - A * a * (b + p₁')) * p₂' + (A - B) * a * b * (p₂' - p₁') +
        B * b * p₁' * p₂' * (q₂ - q₁) := by ring
  have hpos : 0 < (B * b * (a + p₂' * q₂) - A * a * (b + p₂')) * p₁' := by rw [hid]; linarith
  have := (mul_pos_iff_of_pos_right p₁).mp hpos
  linarith

-- Once the mutant is at least as fit as the wild type at a positive concentration, it is strictly
-- fitter at every higher concentration.
theorem wildTypeR0_lt_mutantR0_of_le (hR00 : 0 < R00) (hIC50 : 0 < IC50) (hm : 0 < m)
    (hs : 0 < s) (hs1 : s < 1) (hρ : 0 < ρ) (hσ : -1 < σ) (hσ0 : σ ≤ 0) {D₁ D₂ : ℝ}
    (hD₁ : 0 < D₁) (hD : D₁ < D₂)
    (h : wildTypeR0 R00 IC50 m D₁ ≤ mutantR0 R00 IC50 m s ρ σ D₁) :
    wildTypeR0 R00 IC50 m D₂ < mutantR0 R00 IC50 m s ρ σ D₂ := by
  rw [(cross_iff hIC50 hρ hD₁.le).2] at h
  rw [(cross_iff hIC50 hρ (hD₁.trans hD).le).1]
  have hn : 0 < m * (1 + σ) := mul_pos hm (by linarith)
  have hnm : m * (1 + σ) ≤ m := by nlinarith
  exact cross_step (A := R00) (B := R00 * (1 - s)) (m := m) (n := m * (1 + σ)) (by nlinarith)
    (by nlinarith) (rpow_pos_of_pos hIC50 m) (rpow_pos_of_pos (mul_pos hρ hIC50) _) hn hnm hD₁
    hD h

theorem mutantR0_zero_lt_wildTypeR0_zero (hR00 : 0 < R00) (hm : 0 < m) (hs : 0 < s)
    (hσ : -1 < σ) : mutantR0 R00 IC50 m s ρ σ 0 < wildTypeR0 R00 IC50 m 0 := by
  rw [mutantR0_eq, wildTypeR0_zero (mul_pos hm (by linarith)), wildTypeR0_zero hm]
  nlinarith

-- A crossing below a concentration at which the mutant is fitter (intermediate value theorem).
private theorem exists_crossing (hR00 : 0 < R00) (hIC50 : 0 < IC50) (hm : 0 < m) (hs : 0 < s)
    (hρ : 0 < ρ) (hσ : -1 < σ) {D₁ : ℝ} (hD₁ : 0 ≤ D₁)
    (h : wildTypeR0 R00 IC50 m D₁ < mutantR0 R00 IC50 m s ρ σ D₁) :
    ∃ Dx, 0 < Dx ∧ Dx < D₁ ∧ mutantR0 R00 IC50 m s ρ σ Dx = wildTypeR0 R00 IC50 m Dx := by
  have hg : ContinuousOn (fun D => mutantR0 R00 IC50 m s ρ σ D - wildTypeR0 R00 IC50 m D)
      (Icc 0 D₁) :=
    ((continuousOn_wildTypeR0 (mul_pos hρ hIC50) (mul_pos hm (by linarith))).sub
      (continuousOn_wildTypeR0 hIC50 hm)).mono Icc_subset_Ici_self
  obtain ⟨Dx, ⟨hx0, hx1⟩, hx⟩ := intermediate_value_Ioo hD₁ hg
    ⟨sub_neg.mpr (mutantR0_zero_lt_wildTypeR0_zero hR00 hm hs hσ), sub_pos.mpr h⟩
  exact ⟨Dx, hx0, hx1, sub_eq_zero.mp hx⟩

-- At a positive concentration `Dx` where the two ratios are equal, the mutant is fitter exactly
-- above `Dx`.
theorem wildTypeR0_lt_mutantR0_iff_of_crossing (hR00 : 0 < R00) (hIC50 : 0 < IC50) (hm : 0 < m)
    (hs : 0 < s) (hs1 : s < 1) (hρ : 0 < ρ) (hσ : -1 < σ) (hσ0 : σ ≤ 0) {Dx : ℝ} (hDx : 0 < Dx)
    (hx : mutantR0 R00 IC50 m s ρ σ Dx = wildTypeR0 R00 IC50 m Dx) (hD : 0 ≤ D) :
    wildTypeR0 R00 IC50 m D < mutantR0 R00 IC50 m s ρ σ D ↔ Dx < D := by
  refine ⟨fun hlt => ?_, fun hlt =>
    wildTypeR0_lt_mutantR0_of_le hR00 hIC50 hm hs hs1 hρ hσ hσ0 hDx hlt hx.symm.le⟩
  by_contra hle
  push Not at hle
  rcases hD.lt_or_eq with hD0 | rfl
  · rcases hle.lt_or_eq with hlt' | rfl
    · exact (wildTypeR0_lt_mutantR0_of_le hR00 hIC50 hm hs hs1 hρ hσ hσ0 hD0 hlt' hlt.le).ne hx.symm
    · exact hlt.ne hx.symm
  · exact lt_asymm hlt (mutantR0_zero_lt_wildTypeR0_zero hR00 hm hs hσ)

theorem mutantR0_eq_wildTypeR0_iff_of_crossing (hR00 : 0 < R00) (hIC50 : 0 < IC50) (hm : 0 < m)
    (hs : 0 < s) (hs1 : s < 1) (hρ : 0 < ρ) (hσ : -1 < σ) (hσ0 : σ ≤ 0) {Dx : ℝ} (hDx : 0 < Dx)
    (hx : mutantR0 R00 IC50 m s ρ σ Dx = wildTypeR0 R00 IC50 m Dx) (hD : 0 ≤ D) :
    mutantR0 R00 IC50 m s ρ σ D = wildTypeR0 R00 IC50 m D ↔ D = Dx := by
  refine ⟨fun heq => ?_, fun h => by rw [h]; exact hx⟩
  rcases lt_trichotomy D Dx with hlt | rfl | hgt
  · rcases hD.lt_or_eq with hD0 | rfl
    · exact absurd hx.symm
        (wildTypeR0_lt_mutantR0_of_le hR00 hIC50 hm hs hs1 hρ hσ hσ0 hD0 hlt heq.symm.le).ne
    · exact absurd heq (mutantR0_zero_lt_wildTypeR0_zero hR00 hm hs hσ).ne
  · rfl
  · exact absurd heq.symm
      ((wildTypeR0_lt_mutantR0_iff_of_crossing hR00 hIC50 hm hs hs1 hρ hσ hσ0 hDx hx hD).mpr hgt).ne

theorem mutantR0_lt_wildTypeR0_of_lt_crossing (hR00 : 0 < R00) (hIC50 : 0 < IC50) (hm : 0 < m)
    (hs : 0 < s) (hs1 : s < 1) (hρ : 0 < ρ) (hσ : -1 < σ) (hσ0 : σ ≤ 0) {Dx : ℝ} (hDx : 0 < Dx)
    (hx : mutantR0 R00 IC50 m s ρ σ Dx = wildTypeR0 R00 IC50 m Dx) (hD : 0 ≤ D) (hlt : D < Dx) :
    mutantR0 R00 IC50 m s ρ σ D < wildTypeR0 R00 IC50 m D := by
  rcases lt_trichotomy (mutantR0 R00 IC50 m s ρ σ D) (wildTypeR0 R00 IC50 m D) with h | h | h
  · exact h
  · have heq := mutantR0_eq_wildTypeR0_iff_of_crossing hR00 hIC50 hm hs hs1 hρ hσ hσ0 hDx hx hD
    exact absurd (heq.mp h) hlt.ne
  · have hgt := wildTypeR0_lt_mutantR0_iff_of_crossing hR00 hIC50 hm hs hs1 hρ hσ hσ0 hDx hx hD
    exact absurd (hgt.mp h) (lt_asymm hlt)

-- Either the wild type is strictly fitter at every concentration, or there is a crossing
-- concentration `Dx > 0` below which the wild type is strictly fitter and above which the
-- mutant is.
theorem fitness_dichotomy (hR00 : 0 < R00) (hIC50 : 0 < IC50) (hm : 0 < m) (hs : 0 < s)
    (hs1 : s < 1) (hρ : 0 < ρ) (hσ : -1 < σ) (hσ0 : σ ≤ 0) :
    (∀ D, 0 ≤ D → mutantR0 R00 IC50 m s ρ σ D < wildTypeR0 R00 IC50 m D) ∨
      ∃ Dx, 0 < Dx ∧ (∀ D, 0 ≤ D → D < Dx → mutantR0 R00 IC50 m s ρ σ D < wildTypeR0 R00 IC50 m D) ∧
        mutantR0 R00 IC50 m s ρ σ Dx = wildTypeR0 R00 IC50 m Dx ∧
        ∀ D, Dx < D → wildTypeR0 R00 IC50 m D < mutantR0 R00 IC50 m s ρ σ D := by
  by_cases hC : ∃ D₁, 0 ≤ D₁ ∧ wildTypeR0 R00 IC50 m D₁ < mutantR0 R00 IC50 m s ρ σ D₁
  · obtain ⟨D₁, hD₁, h₁⟩ := hC
    obtain ⟨Dx, hx0, -, hx⟩ := exists_crossing hR00 hIC50 hm hs hρ hσ hD₁ h₁
    refine Or.inr ⟨Dx, hx0, fun D hD hlt =>
      mutantR0_lt_wildTypeR0_of_lt_crossing hR00 hIC50 hm hs hs1 hρ hσ hσ0 hx0 hx hD hlt, hx,
      fun D hD => ?_⟩
    have hgt := wildTypeR0_lt_mutantR0_iff_of_crossing hR00 hIC50 hm hs hs1 hρ hσ hσ0 hx0 hx
      (hx0.trans hD).le
    exact hgt.mpr hD
  · left
    push Not at hC
    intro D hD
    refine lt_of_le_of_ne (hC D hD) fun heq => ?_
    rcases hD.lt_or_eq with hD0 | rfl
    · exact (hC (D + 1) (by linarith)).not_gt
        (wildTypeR0_lt_mutantR0_of_le hR00 hIC50 hm hs hs1 hρ hσ hσ0 hD0 (lt_add_one D) heq.symm.le)
    · exact (mutantR0_zero_lt_wildTypeR0_zero hR00 hm hs hσ).ne heq

-- The mutant is fitter than the wild type at some concentration exactly when its slope is lower
-- (`σ < 0`) or `1 < ρ ^ m * (1 - s)`.
theorem exists_fitter_iff (hR00 : 0 < R00) (hIC50 : 0 < IC50) (hm : 0 < m) (hs : 0 < s)
    (hs1 : s < 1) (hρ : 0 < ρ) (hσ : -1 < σ) (hσ0 : σ ≤ 0) :
    (∃ D, 0 ≤ D ∧ wildTypeR0 R00 IC50 m D < mutantR0 R00 IC50 m s ρ σ D) ↔
      σ < 0 ∨ 1 < ρ ^ m * (1 - s) := by
  have ha : 0 < IC50 ^ m := rpow_pos_of_pos hIC50 m
  have hρm : 0 < ρ ^ m := rpow_pos_of_pos hρ m
  have hB : 0 < R00 * (1 - s) := by nlinarith
  have hBA : R00 * (1 - s) < R00 := by nlinarith
  constructor
  · rintro ⟨D, hD, hlt⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨hσ', hρs⟩ := hcon
    have hσ00 : σ = 0 := le_antisymm hσ0 hσ'
    rw [(cross_iff hIC50 hρ hD).1, hσ00, add_zero, mul_one, mul_rpow hρ.le hIC50.le] at hlt
    have hDm : 0 ≤ D ^ m := rpow_nonneg hD m
    nlinarith [mul_nonneg (mul_pos hR00 ha).le (mul_nonneg (sub_nonneg.mpr hρs) hDm),
      mul_pos (mul_pos hR00 ha) (mul_pos (mul_pos hs hρm) ha)]
  · intro h
    rcases hσ0.lt_or_eq with hneg | hσ00
    · have hn : 0 < m * (1 + σ) := mul_pos hm (by linarith)
      have hc : 0 < m - m * (1 + σ) := by nlinarith
      have hb : 0 < (ρ * IC50) ^ (m * (1 + σ)) := rpow_pos_of_pos (mul_pos hρ hIC50) _
      set b := (ρ * IC50) ^ (m * (1 + σ)) with hb_def
      set X := ((R00 - R00 * (1 - s)) * IC50 ^ m * b + R00 * IC50 ^ m) /
        (R00 * (1 - s) * b) + 1 with hX_def
      have hBb : 0 < R00 * (1 - s) * b := mul_pos hB hb
      have hX1 : 1 ≤ X := by
        have : 0 ≤ ((R00 - R00 * (1 - s)) * IC50 ^ m * b + R00 * IC50 ^ m) /
            (R00 * (1 - s) * b) := by
          apply div_nonneg _ hBb.le
          have := mul_pos (mul_pos (sub_pos.mpr hBA) ha) hb
          nlinarith
        linarith
      have hkey : R00 * (1 - s) * b * X =
          (R00 - R00 * (1 - s)) * IC50 ^ m * b + R00 * IC50 ^ m + R00 * (1 - s) * b := by
        rw [hX_def, mul_add, mul_div_cancel₀ _ hBb.ne', mul_one]
      set D₁ := X ^ (1 / (m - m * (1 + σ))) with hD₁_def
      have hD₁1 : 1 ≤ D₁ := one_le_rpow hX1 (by positivity)
      have hD₁c : D₁ ^ (m - m * (1 + σ)) = X := by
        rw [hD₁_def, ← rpow_mul (by linarith), one_div_mul_cancel hc.ne', rpow_one]
      have hD₁m : D₁ ^ m = D₁ ^ (m * (1 + σ)) * X := by
        rw [← hD₁c, ← rpow_add (by linarith)]
        ring_nf
      have hp : 1 ≤ D₁ ^ (m * (1 + σ)) := one_le_rpow hD₁1 hn.le
      refine ⟨D₁, by linarith, ?_⟩
      rw [(cross_iff hIC50 hρ (by linarith)).1, hD₁m]
      have hY : 0 < (R00 - R00 * (1 - s)) * IC50 ^ m * b + R00 * (1 - s) * b := by
        have := mul_pos (mul_pos (sub_pos.mpr hBA) ha) hb
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hp hY.le]
    · have hρs : 1 < ρ ^ m * (1 - s) := h.resolve_left (by rw [hσ00]; exact lt_irrefl 0)
      have hb' : (ρ * IC50) ^ (m * (1 + σ)) = ρ ^ m * IC50 ^ m := by
        rw [hσ00, add_zero, mul_one, mul_rpow hρ.le hIC50.le]
      have hG : 0 < R00 * (1 - s) * (ρ ^ m * IC50 ^ m) - R00 * IC50 ^ m := by
        have := mul_pos (mul_pos hR00 ha) (sub_pos.mpr hρs)
        nlinarith
      set G := R00 * (1 - s) * (ρ ^ m * IC50 ^ m) - R00 * IC50 ^ m with hG_def
      set Y := (R00 - R00 * (1 - s)) * IC50 ^ m * (ρ ^ m * IC50 ^ m) / G + 1 with hY_def
      have hY1 : 1 ≤ Y := by
        have : 0 ≤ (R00 - R00 * (1 - s)) * IC50 ^ m * (ρ ^ m * IC50 ^ m) / G := by
          apply div_nonneg _ hG.le
          have := mul_pos (mul_pos (sub_pos.mpr hBA) ha) (mul_pos hρm ha)
          linarith
        linarith
      have hkey : G * Y = (R00 - R00 * (1 - s)) * IC50 ^ m * (ρ ^ m * IC50 ^ m) + G := by
        rw [hY_def, mul_add, mul_div_cancel₀ _ hG.ne', mul_one]
      set D₁ := Y ^ (1 / m) with hD₁_def
      have hD₁ : 0 ≤ D₁ := rpow_nonneg (by linarith) _
      have hD₁m : D₁ ^ m = Y := by
        rw [hD₁_def, ← rpow_mul (by linarith), one_div_mul_cancel hm.ne', rpow_one]
      refine ⟨D₁, hD₁, ?_⟩
      rw [(cross_iff hIC50 hρ hD₁).1, hb', hσ00, add_zero, mul_one, hD₁m]
      nlinarith

theorem wildTypeGrowthWindow_eq (hR00 : 1 < R00) (hIC50 : 0 < IC50) (hm : 0 < m) :
    wildTypeGrowthWindow R00 IC50 m = Ico 0 (IC50 * (R00 - 1) ^ (1 / m)) := by
  ext D
  simp only [wildTypeGrowthWindow, mem_ofPred_eq, mem_Ico]
  exact ⟨fun ⟨hD, h⟩ => ⟨hD, (one_lt_wildTypeR0_iff hR00 hIC50 hm hD).mp h⟩,
    fun ⟨hD, h⟩ => ⟨hD, (one_lt_wildTypeR0_iff hR00 hIC50 hm hD).mpr h⟩⟩

theorem one_lt_mutantR0_iff (hR00 : 0 < R00) (hIC50 : 0 < IC50) (hm : 0 < m) (hs1 : s < 1)
    (hρ : 0 < ρ) (hσ : -1 < σ) (hD : 0 ≤ D) :
    1 < mutantR0 R00 IC50 m s ρ σ D ↔
      1 < R00 * (1 - s) ∧ D < ρ * IC50 * (R00 * (1 - s) - 1) ^ (1 / (m * (1 + σ))) := by
  have hn : 0 < m * (1 + σ) := mul_pos hm (by linarith)
  rw [mutantR0_eq]
  by_cases hB : 1 < R00 * (1 - s)
  · rw [one_lt_wildTypeR0_iff hB (mul_pos hρ hIC50) hn hD]
    exact ⟨fun h => ⟨hB, h⟩, fun h => h.2⟩
  · have := wildTypeR0_le (A := R00 * (1 - s)) (by nlinarith) (mul_pos hρ hIC50) hn hD
    exact ⟨fun h => absurd (h.trans_le this) hB, fun h => absurd h.1 hB⟩

-- The mutant selection window is nonempty exactly when the mutant grows without drug,
-- `1 < R00 * (1 - s)`, and its growth threshold `Dmut` exceeds the wild type's, `Dwt`.
theorem mutantSelectionWindow_nonempty_iff (hR00 : 1 < R00) (hIC50 : 0 < IC50) (hm : 0 < m)
    (hs : 0 < s) (hs1 : s < 1) (hρ : 0 < ρ) (hσ : -1 < σ) (hσ0 : σ ≤ 0) {Dwt Dmut : ℝ}
    (hDwt : Dwt = IC50 * (R00 - 1) ^ (1 / m))
    (hDmut : Dmut = ρ * IC50 * (R00 * (1 - s) - 1) ^ (1 / (m * (1 + σ)))) :
    (mutantSelectionWindow R00 IC50 m s ρ σ).Nonempty ↔ 1 < R00 * (1 - s) ∧ Dwt < Dmut := by
  have hR0 : 0 < R00 := by linarith
  have hn : 0 < m * (1 + σ) := mul_pos hm (by linarith)
  have hK' : 0 < ρ * IC50 := mul_pos hρ hIC50
  have hDwt0 : 0 ≤ Dwt := hDwt ▸ mul_nonneg hIC50.le (rpow_nonneg (by linarith) _)
  have hwt1 : wildTypeR0 R00 IC50 m Dwt = 1 := hDwt ▸ wildTypeR0_threshold hR00 hIC50 hm
  have hM : ∀ D, 0 ≤ D → (1 < mutantR0 R00 IC50 m s ρ σ D ↔ 1 < R00 * (1 - s) ∧ D < Dmut) :=
    fun D hD => hDmut ▸ one_lt_mutantR0_iff hR0 hIC50 hm hs1 hρ hσ hD
  have hanti := wildTypeR0_strictAntiOn hR0 hIC50 hm
  constructor
  · rintro ⟨D₁, hD₁, hlt, h1⟩
    obtain ⟨hB, hD₁m⟩ := (hM D₁ hD₁).mp h1
    have hmut1 : mutantR0 R00 IC50 m s ρ σ Dmut = 1 := by
      rw [hDmut, mutantR0_eq]; exact wildTypeR0_threshold hB hK' hn
    have hD₁0 : 0 < D₁ := by
      rcases hD₁.lt_or_eq with h | rfl
      · exact h
      · exact absurd hlt (lt_asymm (mutantR0_zero_lt_wildTypeR0_zero hR0 hm hs hσ))
    have hlt' := wildTypeR0_lt_mutantR0_of_le hR0 hIC50 hm hs hs1 hρ hσ hσ0 hD₁0 hD₁m hlt.le
    refine ⟨hB, lt_of_not_ge fun hle => ?_⟩
    have := hanti.antitoneOn (hD₁.trans hD₁m.le) hDwt0 hle
    linarith
  · rintro ⟨hB, hlt⟩
    have hDmut0 : 0 < Dmut := hDwt0.trans_lt hlt
    have hmut1 : mutantR0 R00 IC50 m s ρ σ Dmut = 1 := by
      rw [hDmut, mutantR0_eq]; exact wildTypeR0_threshold hB hK' hn
    have hwt : wildTypeR0 R00 IC50 m Dmut < 1 := hwt1 ▸ hanti hDwt0 hDmut0.le hlt
    rcases fitness_dichotomy hR0 hIC50 hm hs hs1 hρ hσ hσ0 with hall | ⟨Dx, hx0, hbelow, hx, habove⟩
    · linarith [hall Dmut hDmut0.le]
    · have hxD : Dx < Dmut := by
        by_contra hle
        push Not at hle
        rcases hle.lt_or_eq with hlt' | heq
        · linarith [hbelow Dmut hDmut0.le hlt']
        · rw [heq] at hmut1 hwt; linarith
      exact ⟨(Dx + Dmut) / 2, by linarith, habove _ (by linarith),
        (hM _ (by linarith)).mpr ⟨hB, by linarith⟩⟩

-- The ranges of concentration when the mutant selection window is nonempty.
private theorem ranges_of_nonempty (hR00 : 1 < R00) (hIC50 : 0 < IC50) (hm : 0 < m)
    (hs : 0 < s) (hs1 : s < 1) (hρ : 0 < ρ) (hσ : -1 < σ) (hσ0 : σ ≤ 0) {Dwt Dmut : ℝ}
    (hDwt : Dwt = IC50 * (R00 - 1) ^ (1 / m))
    (hDmut : Dmut = ρ * IC50 * (R00 * (1 - s) - 1) ^ (1 / (m * (1 + σ))))
    (hne : (mutantSelectionWindow R00 IC50 m s ρ σ).Nonempty) :
    ∃ Dx, 0 < Dx ∧ Dx < Dwt ∧ Dwt < Dmut ∧
      mutantSelectionWindow R00 IC50 m s ρ σ = Ioo Dx Dmut ∧
      {D | 0 ≤ D ∧ wildTypeR0 R00 IC50 m D ≤ 1 ∧ mutantR0 R00 IC50 m s ρ σ D ≤ 1} = Ici Dmut ∧
      (∀ D, 0 ≤ D → (mutantR0 R00 IC50 m s ρ σ D = wildTypeR0 R00 IC50 m D ↔ D = Dx)) ∧
      (∀ D, 0 ≤ D → D < Dx → mutantR0 R00 IC50 m s ρ σ D < wildTypeR0 R00 IC50 m D) := by
  have hR0 : 0 < R00 := by linarith
  have hW : ∀ D, 0 ≤ D → (1 < wildTypeR0 R00 IC50 m D ↔ D < Dwt) :=
    fun D hD => hDwt ▸ one_lt_wildTypeR0_iff hR00 hIC50 hm hD
  have hM : ∀ D, 0 ≤ D → (1 < mutantR0 R00 IC50 m s ρ σ D ↔ 1 < R00 * (1 - s) ∧ D < Dmut) :=
    fun D hD => hDmut ▸ one_lt_mutantR0_iff hR0 hIC50 hm hs1 hρ hσ hD
  obtain ⟨hB, hwm⟩ :=
    (mutantSelectionWindow_nonempty_iff hR00 hIC50 hm hs hs1 hρ hσ hσ0 hDwt hDmut).mp hne
  obtain ⟨D₁, hD₁, hlt₁, h1₁⟩ := hne
  obtain ⟨Dx, hx0, hxD₁, hx⟩ := exists_crossing hR0 hIC50 hm hs hρ hσ hD₁ hlt₁
  have hC : ∀ D, 0 ≤ D →
      (wildTypeR0 R00 IC50 m D < mutantR0 R00 IC50 m s ρ σ D ↔ Dx < D) :=
    fun D hD => wildTypeR0_lt_mutantR0_iff_of_crossing hR0 hIC50 hm hs hs1 hρ hσ hσ0 hx0 hx hD
  have hmanti := wildTypeR0_strictAntiOn (A := R00 * (1 - s)) (K := ρ * IC50)
    (h := m * (1 + σ)) (mul_pos hR0 (by linarith)) (mul_pos hρ hIC50) (mul_pos hm (by linarith))
  have hxwt : Dx < Dwt := by
    have h1x : 1 < mutantR0 R00 IC50 m s ρ σ Dx := h1₁.trans (hmanti hx0.le hD₁ hxD₁)
    exact (hW Dx hx0.le).mp (hx ▸ h1x)
  have hDwt0 : 0 ≤ Dwt := hx0.le.trans hxwt.le
  refine ⟨Dx, hx0, hxwt, hwm, ?_, ?_, fun D hD =>
    mutantR0_eq_wildTypeR0_iff_of_crossing hR0 hIC50 hm hs hs1 hρ hσ hσ0 hx0 hx hD,
    fun D hD hlt =>
      mutantR0_lt_wildTypeR0_of_lt_crossing hR0 hIC50 hm hs hs1 hρ hσ hσ0 hx0 hx hD hlt⟩
  · ext D
    simp only [mutantSelectionWindow, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨hD, hlt, h1⟩
      exact ⟨(hC D hD).mp hlt, ((hM D hD).mp h1).2⟩
    · rintro ⟨hxD, hDm⟩
      have hD : 0 ≤ D := hx0.le.trans hxD.le
      exact ⟨hD, (hC D hD).mpr hxD, (hM D hD).mpr ⟨hB, hDm⟩⟩
  · ext D
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨hD, -, h1⟩
      by_contra hlt
      push Not at hlt
      exact h1.not_gt ((hM D hD).mpr ⟨hB, hlt⟩)
    · intro hD
      have hD0 : 0 ≤ D := hDwt0.trans (hwm.le.trans hD)
      refine ⟨hD0, ?_, ?_⟩
      · exact not_lt.mp fun h => (lt_irrefl D) (((hW D hD0).mp h).trans (hwm.trans_le hD))
      · exact not_lt.mp fun h => (lt_irrefl D) (((hM D hD0).mp h).2.trans_le hD)

-- When the mutant selection window is empty.
private theorem ranges_of_empty (hR00 : 1 < R00) (hIC50 : 0 < IC50) (hm : 0 < m)
    (hs : 0 < s) (hs1 : s < 1) (hρ : 0 < ρ) (hσ : -1 < σ) (hσ0 : σ ≤ 0) {Dwt : ℝ}
    (hDwt : Dwt = IC50 * (R00 - 1) ^ (1 / m))
    (he : mutantSelectionWindow R00 IC50 m s ρ σ = ∅) :
    {D | 0 ≤ D ∧ wildTypeR0 R00 IC50 m D ≤ 1 ∧ mutantR0 R00 IC50 m s ρ σ D ≤ 1} = Ici Dwt ∧
      ∀ D ∈ wildTypeGrowthWindow R00 IC50 m,
        mutantR0 R00 IC50 m s ρ σ D < wildTypeR0 R00 IC50 m D := by
  have hR0 : 0 < R00 := by linarith
  have hW : ∀ D, 0 ≤ D → (1 < wildTypeR0 R00 IC50 m D ↔ D < Dwt) :=
    fun D hD => hDwt ▸ one_lt_wildTypeR0_iff hR00 hIC50 hm hD
  have hDwt0 : 0 ≤ Dwt := hDwt ▸ mul_nonneg hIC50.le (rpow_nonneg (by linarith) _)
  have hnot : ∀ D, 0 ≤ D → wildTypeR0 R00 IC50 m D < mutantR0 R00 IC50 m s ρ σ D →
      mutantR0 R00 IC50 m s ρ σ D ≤ 1 := fun D hD hlt => not_lt.mp fun h1 =>
    (he ▸ (show D ∈ mutantSelectionWindow R00 IC50 m s ρ σ from ⟨hD, hlt, h1⟩) : D ∈ (∅ : Set ℝ))
  constructor
  · ext D
    simp only [mem_ofPred_eq, mem_Ici]
    constructor
    · rintro ⟨hD, h1, -⟩
      exact not_lt.mp fun h => h1.not_gt ((hW D hD).mpr h)
    · intro hD
      have hD0 : 0 ≤ D := hDwt0.trans hD
      have hw : wildTypeR0 R00 IC50 m D ≤ 1 := not_lt.mp fun h => ((hW D hD0).mp h).not_ge hD
      refine ⟨hD0, hw, ?_⟩
      rcases le_or_gt (mutantR0 R00 IC50 m s ρ σ D) (wildTypeR0 R00 IC50 m D) with h | h
      · exact h.trans hw
      · exact hnot D hD0 h
  · rintro D ⟨hD, h1⟩
    rcases lt_trichotomy (mutantR0 R00 IC50 m s ρ σ D) (wildTypeR0 R00 IC50 m D) with h | h | h
    · exact h
    · exfalso
      rcases fitness_dichotomy hR0 hIC50 hm hs hs1 hρ hσ hσ0 with hall | ⟨Dx, hx0, -, hx, -⟩
      · exact (hall D hD).ne h
      · have hDx : D = Dx :=
          (mutantR0_eq_wildTypeR0_iff_of_crossing hR0 hIC50 hm hs hs1 hρ hσ hσ0 hx0 hx hD).mp h
        -- the mutant grows at the crossing, so the window is nonempty
        have hmut : 1 < mutantR0 R00 IC50 m s ρ σ Dx := by rw [← hDx, h]; exact h1
        have hne : (mutantSelectionWindow R00 IC50 m s ρ σ).Nonempty := by
          obtain ⟨hB, hxm⟩ := (one_lt_mutantR0_iff hR0 hIC50 hm hs1 hρ hσ hx0.le).mp hmut
          refine ⟨(Dx + ρ * IC50 * (R00 * (1 - s) - 1) ^ (1 / (m * (1 + σ)))) / 2,
            by linarith, ?_, ?_⟩
          · exact (wildTypeR0_lt_mutantR0_iff_of_crossing hR0 hIC50 hm hs hs1 hρ hσ hσ0 hx0 hx
              (by linarith)).mpr (by linarith)
          · exact (one_lt_mutantR0_iff hR0 hIC50 hm hs1 hρ hσ (by linarith)).mpr
              ⟨hB, by linarith⟩
        rw [he] at hne
        exact not_nonempty_empty hne
    · exact absurd (h1.trans h) (hnot D hD h).not_gt

end Model

/-! ### Time spent in the windows under first-order elimination -/

section Time

variable {k D₀ c t : ℝ}

private theorem halfLife_mul_logb (hk : 0 < k) (hD₀ : 0 < D₀) (hc : 0 < c) :
    halfLife k * logb 2 (D₀ / c) = (log D₀ - log c) / k := by
  rw [halfLife, logb, log_div hD₀.ne' hc.ne']
  have : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  field_simp

private theorem amount_lt_iff (hk : 0 < k) (hD₀ : 0 < D₀) (hc : 0 < c) :
    amount k 0 D₀ t < c ↔ halfLife k * logb 2 (D₀ / c) < t := by
  rw [halfLife_mul_logb hk hD₀ hc, div_lt_iff₀ hk, amount_bolus,
    ← log_lt_log_iff (mul_pos hD₀ (exp_pos _)) hc, log_mul hD₀.ne' (exp_pos _).ne', log_exp]
  constructor <;> intro h <;> linarith

private theorem lt_amount_iff (hk : 0 < k) (hD₀ : 0 < D₀) (hc : 0 < c) :
    c < amount k 0 D₀ t ↔ t < halfLife k * logb 2 (D₀ / c) := by
  rw [halfLife_mul_logb hk hD₀ hc, lt_div_iff₀ hk, amount_bolus,
    ← log_lt_log_iff hc (mul_pos hD₀ (exp_pos _)), log_mul hD₀.ne' (exp_pos _).ne', log_exp]
  constructor <;> intro h <;> linarith

private theorem halfLife_mul_logb_nonneg (hk : 0 < k) (hc : 0 < c) (hcD : c ≤ D₀) :
    0 ≤ halfLife k * logb 2 (D₀ / c) :=
  mul_nonneg (div_pos (log_pos one_lt_two) hk).le
    (logb_nonneg one_lt_two ((one_le_div hc).mpr hcD))

private theorem times_in_Ioo {a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : a < b) (hbD : b ≤ D₀) :
    {t | 0 ≤ t ∧ amount k 0 D₀ t ∈ Ioo a b} =
      Ioo (halfLife k * logb 2 (D₀ / b)) (halfLife k * logb 2 (D₀ / a)) := by
  have hb0 : 0 < b := ha.trans hb
  have hD₀ : 0 < D₀ := hb0.trans_le hbD
  have h0 := halfLife_mul_logb_nonneg hk hb0 hbD
  ext t
  simp only [mem_ofPred_eq, mem_Ioo, lt_amount_iff hk hD₀ ha, amount_lt_iff hk hD₀ hb0]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h0.trans h1.le, h2, h1⟩

private theorem times_in_Ico {b : ℝ} (hk : 0 < k) (hb : 0 < b) (hbD : b ≤ D₀) :
    {t | 0 ≤ t ∧ amount k 0 D₀ t ∈ Ico 0 b} = Ioi (halfLife k * logb 2 (D₀ / b)) := by
  have hD₀ : 0 < D₀ := hb.trans_le hbD
  have h0 := halfLife_mul_logb_nonneg hk hb hbD
  ext t
  simp only [mem_ofPred_eq, mem_Ico, mem_Ioi, amount_lt_iff hk hD₀ hb]
  constructor
  · rintro ⟨-, -, h⟩
    exact h
  · intro h
    refine ⟨h0.trans h.le, ?_, h⟩
    rw [amount_bolus]
    positivity

-- The time a concentration decaying from `D₀ > a` spends in `Set.Ioo a b`.
private theorem volume_times_in_Ioo {a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hab : a < b)
    (haD : a < D₀) :
    volume {t | 0 ≤ t ∧ amount k 0 D₀ t ∈ Ioo a b} =
      ENNReal.ofReal (halfLife k * (logb 2 (D₀ / a) - max (logb 2 (D₀ / b)) 0)) := by
  have hb : 0 < b := ha.trans hab
  have hD₀ : 0 < D₀ := ha.trans haD
  have hh : 0 < halfLife k := div_pos (log_pos one_lt_two) hk
  have hsub : Ioo (max (halfLife k * logb 2 (D₀ / b)) 0) (halfLife k * logb 2 (D₀ / a)) ⊆
      {t | 0 ≤ t ∧ amount k 0 D₀ t ∈ Ioo a b} := by
    rintro t ⟨h1, h2⟩
    exact ⟨(le_max_right _ _).trans h1.le, (lt_amount_iff hk hD₀ ha).mpr h2,
      (amount_lt_iff hk hD₀ hb).mpr ((le_max_left _ _).trans_lt h1)⟩
  have hsup : {t | 0 ≤ t ∧ amount k 0 D₀ t ∈ Ioo a b} ⊆
      Icc (max (halfLife k * logb 2 (D₀ / b)) 0) (halfLife k * logb 2 (D₀ / a)) := by
    rintro t ⟨h0, h1, h2⟩
    exact ⟨max_le ((amount_lt_iff hk hD₀ hb).mp h2).le h0, ((lt_amount_iff hk hD₀ ha).mp h1).le⟩
  rw [mul_sub, mul_max_of_nonneg _ _ hh.le, mul_zero]
  refine le_antisymm ((measure_mono hsup).trans_eq Real.volume_Icc) ?_
  rw [← Real.volume_Ioo]
  exact measure_mono hsub

private theorem sInf_times_in_Ico {b : ℝ} (hk : 0 < k) (hb : 0 < b) (hbD : b ≤ D₀) :
    sInf {t | 0 ≤ t ∧ amount k 0 D₀ t ∈ Ico 0 b} = halfLife k * logb 2 (D₀ / b) := by
  rw [times_in_Ico hk hb hbD, csInf_Ioi]

private theorem two_rpow_eq_amount {T : ℝ} (D₀ t : ℝ) :
    D₀ * (2 : ℝ) ^ (-t / T) = amount (log 2 / T) 0 D₀ t := by
  rw [amount_bolus, rpow_def_of_pos two_pos, show log 2 * (-t / T) = -(log 2 / T) * t by ring]

private theorem halfLife_log_two_div {T : ℝ} (hT : 0 < T) : halfLife (log 2 / T) = T := by
  rw [halfLife]
  field_simp [(log_pos one_lt_two).ne']

end Time

/-! ### The selection ranges -/

/-- **Selection ranges of the mutant selection window model.** Let `R00 > 1`, `IC50 > 0`,
`m > 0`, `0 < s < 1`, `ρ > 1` and `-1 < σ ≤ 0`. Write `R₀ D = wildTypeR0 R00 IC50 m D`, which is
`response R00 (-R00) IC50 m D`, and `R₀' D = mutantR0 R00 IC50 m s ρ σ D`, which is
`response (R00 * (1 - s)) (-(R00 * (1 - s))) (ρ * IC50) (m * (1 + σ)) D`, for the basic
reproductive ratios of the wild type and of the resistant mutant at drug concentration `D`; and
let `Dwt = IC50 * (R00 - 1) ^ (1 / m)` and
`Dmut = ρ * IC50 * (R00 * (1 - s) - 1) ^ (1 / (m * (1 + σ)))`. Then:

1. for `D ≥ 0`, `R₀ D = R00 / (1 + (D / IC50) ^ m)` and
   `R₀' D = R00 * (1 - s) / (1 + (D / (ρ * IC50)) ^ (m * (1 + σ)))`;
2. either `R₀' D < R₀ D` for every `D ≥ 0`, or there is `Dx > 0` with `R₀' D < R₀ D` for
   `0 ≤ D < Dx`, `R₀' Dx = R₀ Dx` and `R₀ D < R₀' D` for every `D > Dx`; and `R₀ D < R₀' D` for
   some `D ≥ 0` if and only if `σ < 0` or `1 < ρ ^ m * (1 - s)`;
3. the wild-type growth window is `Set.Ico 0 Dwt`;
4. the mutant selection window is nonempty if and only if `1 < R00 * (1 - s)` and `Dwt < Dmut`;
5. if it is nonempty, its upper bounds are exactly the `D ≥ 0` at which neither strain grows,
   `R₀ D ≤ 1` and `R₀' D ≤ 1`;
6. if it is nonempty, then for some `Dx` with `0 < Dx < Dwt < Dmut`, the only `D ≥ 0` with
   `R₀' D = R₀ D`, the window is `Set.Ioo Dx Dmut`, and the concentrations `D ≥ 0` fall into
   four ranges, in decreasing order: neither strain grows on `Set.Ici Dmut`; the mutant selection
   window outside the wild-type growth window is `Set.Ico Dwt Dmut`; the two windows overlap on
   `Set.Ioo Dx Dwt`; and the wild-type growth window outside the mutant selection window is
   `Set.Icc 0 Dx`, where `R₀' D < R₀ D` for `D < Dx`;
7. if the mutant selection window is empty, neither strain grows exactly on `Set.Ici Dwt`, and
   `R₀' D < R₀ D` on the wild-type growth window;
8. under first-order elimination after a last dose `D₀ > Dwt`, with concentration
   `amount k 0 D₀ t`, which is `D₀ * exp (-k * t)`, at time `t ≥ 0` and rate `k > 0`, a shorter
   half-life (`halfLife k₁ < halfLife k₂` for rates `k₁, k₂ > 0`, where `halfLife k = log 2 / k`)
   strictly shortens the time spent in a nonempty mutant selection window (the Lebesgue measure of
   the times `t ≥ 0` at which the concentration lies in it) and strictly hastens entry into the
   wild-type growth window (the infimum of the times `t ≥ 0` at which the concentration lies in
   it).

Source: D. I. S. Rosenbloom, A. L. Hill, S. A. Rabi, R. F. Siliciano and M. A. Nowak, Nat. Med.
18 (2012), 1378–1385, Results ("Defining the mutant selection window", Equations 1–2 and
Figure 1; "The MSW explains therapy outcome patterns") and Methods ("Pharmacokinetics,
pharmacodynamics, and the mutant selection window"), for the model, the two windows, the
suppression of both strains above the mutant selection window, the up to four ranges that the
concentration passes through after a dose, the trade-off of the half-life and first-order
elimination. The crossing dichotomy and its criterion, the criterion for a nonempty window, the
closed-form thresholds, the ranges as intervals, the empty case and the strict comparisons of
times are elementary consequences of Equations 1–2 that the paper does not state; the caption of
its Figure 1a calls a resistant strain fitter at higher concentrations, which by clause 2 needs
`σ < 0` or `1 < ρ ^ m * (1 - s)`. -/
theorem selection_ranges {R00 IC50 m s ρ σ Dwt Dmut : ℝ} (hR00 : 1 < R00) (hIC50 : 0 < IC50)
    (hm : 0 < m) (hs : 0 < s) (hs1 : s < 1) (hρ : 1 < ρ) (hσ : -1 < σ) (hσ0 : σ ≤ 0)
    (hDwt : Dwt = IC50 * (R00 - 1) ^ (1 / m))
    (hDmut : Dmut = ρ * IC50 * (R00 * (1 - s) - 1) ^ (1 / (m * (1 + σ)))) :
    (∀ D, 0 ≤ D → wildTypeR0 R00 IC50 m D = R00 / (1 + (D / IC50) ^ m) ∧
      mutantR0 R00 IC50 m s ρ σ D = R00 * (1 - s) / (1 + (D / (ρ * IC50)) ^ (m * (1 + σ)))) ∧
    ((∀ D, 0 ≤ D → mutantR0 R00 IC50 m s ρ σ D < wildTypeR0 R00 IC50 m D) ∨
      ∃ Dx, 0 < Dx ∧
        (∀ D, 0 ≤ D → D < Dx → mutantR0 R00 IC50 m s ρ σ D < wildTypeR0 R00 IC50 m D) ∧
        mutantR0 R00 IC50 m s ρ σ Dx = wildTypeR0 R00 IC50 m Dx ∧
        ∀ D, Dx < D → wildTypeR0 R00 IC50 m D < mutantR0 R00 IC50 m s ρ σ D) ∧
    ((∃ D, 0 ≤ D ∧ wildTypeR0 R00 IC50 m D < mutantR0 R00 IC50 m s ρ σ D) ↔
      σ < 0 ∨ 1 < ρ ^ m * (1 - s)) ∧
    wildTypeGrowthWindow R00 IC50 m = Ico 0 Dwt ∧
    ((mutantSelectionWindow R00 IC50 m s ρ σ).Nonempty ↔ 1 < R00 * (1 - s) ∧ Dwt < Dmut) ∧
    ((mutantSelectionWindow R00 IC50 m s ρ σ).Nonempty →
      upperBounds (mutantSelectionWindow R00 IC50 m s ρ σ) =
        {D | 0 ≤ D ∧ wildTypeR0 R00 IC50 m D ≤ 1 ∧ mutantR0 R00 IC50 m s ρ σ D ≤ 1}) ∧
    ((mutantSelectionWindow R00 IC50 m s ρ σ).Nonempty → ∃ Dx, 0 < Dx ∧ Dx < Dwt ∧ Dwt < Dmut ∧
      mutantSelectionWindow R00 IC50 m s ρ σ = Ioo Dx Dmut ∧
      {D | 0 ≤ D ∧ wildTypeR0 R00 IC50 m D ≤ 1 ∧ mutantR0 R00 IC50 m s ρ σ D ≤ 1} = Ici Dmut ∧
      mutantSelectionWindow R00 IC50 m s ρ σ \ wildTypeGrowthWindow R00 IC50 m = Ico Dwt Dmut ∧
      mutantSelectionWindow R00 IC50 m s ρ σ ∩ wildTypeGrowthWindow R00 IC50 m = Ioo Dx Dwt ∧
      wildTypeGrowthWindow R00 IC50 m \ mutantSelectionWindow R00 IC50 m s ρ σ = Icc 0 Dx ∧
      (∀ D, 0 ≤ D → (mutantR0 R00 IC50 m s ρ σ D = wildTypeR0 R00 IC50 m D ↔ D = Dx)) ∧
      ∀ D, 0 ≤ D → D < Dx → mutantR0 R00 IC50 m s ρ σ D < wildTypeR0 R00 IC50 m D) ∧
    (mutantSelectionWindow R00 IC50 m s ρ σ = ∅ →
      {D | 0 ≤ D ∧ wildTypeR0 R00 IC50 m D ≤ 1 ∧ mutantR0 R00 IC50 m s ρ σ D ≤ 1} = Ici Dwt ∧
      ∀ D ∈ wildTypeGrowthWindow R00 IC50 m,
        mutantR0 R00 IC50 m s ρ σ D < wildTypeR0 R00 IC50 m D) ∧
    ∀ k₁ k₂ D₀, 0 < k₁ → 0 < k₂ → halfLife k₁ < halfLife k₂ → Dwt < D₀ →
      ((mutantSelectionWindow R00 IC50 m s ρ σ).Nonempty →
        volume {t | 0 ≤ t ∧ amount k₁ 0 D₀ t ∈ mutantSelectionWindow R00 IC50 m s ρ σ} <
          volume {t | 0 ≤ t ∧ amount k₂ 0 D₀ t ∈ mutantSelectionWindow R00 IC50 m s ρ σ}) ∧
      sInf {t | 0 ≤ t ∧ amount k₁ 0 D₀ t ∈ wildTypeGrowthWindow R00 IC50 m} <
        sInf {t | 0 ≤ t ∧ amount k₂ 0 D₀ t ∈ wildTypeGrowthWindow R00 IC50 m} := by
  have hR0 : 0 < R00 := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hWGW : wildTypeGrowthWindow R00 IC50 m = Ico 0 Dwt :=
    hDwt ▸ wildTypeGrowthWindow_eq hR00 hIC50 hm
  have hDwt0 : 0 < Dwt := hDwt ▸ mul_pos hIC50 (rpow_pos_of_pos (by linarith) _)
  refine ⟨fun D hD => ⟨wildTypeR0_eq hIC50 hD, wildTypeR0_eq (mul_pos hρ0 hIC50) hD⟩,
    fitness_dichotomy hR0 hIC50 hm hs hs1 hρ0 hσ hσ0,
    exists_fitter_iff hR0 hIC50 hm hs hs1 hρ0 hσ hσ0, hWGW,
    mutantSelectionWindow_nonempty_iff hR00 hIC50 hm hs hs1 hρ0 hσ hσ0 hDwt hDmut,
    fun hne => ?_, fun hne => ?_,
    ranges_of_empty hR00 hIC50 hm hs hs1 hρ0 hσ hσ0 hDwt,
    fun k₁ k₂ D₀ hk₁ hk₂ hT hD₀ => ⟨fun hne => ?_, ?_⟩⟩
  · obtain ⟨Dx, -, hxw, hwm, hMSW, hS, -⟩ :=
      ranges_of_nonempty hR00 hIC50 hm hs hs1 hρ0 hσ hσ0 hDwt hDmut hne
    rw [hMSW, hS, upperBounds_Ioo (hxw.trans hwm)]
  · obtain ⟨Dx, hx0, hxw, hwm, hMSW, hS, heq, hlt⟩ :=
      ranges_of_nonempty hR00 hIC50 hm hs hs1 hρ0 hσ hσ0 hDwt hDmut hne
    refine ⟨Dx, hx0, hxw, hwm, hMSW, hS, ?_, ?_, ?_, heq, hlt⟩
    · rw [hMSW, hWGW]
      ext D
      simp only [mem_sdiff, mem_Ioo, mem_Ico, not_and, not_lt]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h3 (hx0.le.trans h1.le), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hxw.trans_le h1, h2⟩, fun _ => h1⟩
    · rw [hMSW, hWGW]
      ext D
      simp only [mem_inter_iff, mem_Ioo, mem_Ico]
      constructor
      · rintro ⟨⟨h1, -⟩, -, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.trans hwm⟩, hx0.le.trans h1.le, h2⟩
    · rw [hMSW, hWGW]
      ext D
      simp only [mem_sdiff, mem_Ioo, mem_Ico, mem_Icc, not_and, not_lt]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, not_lt.mp fun h => (h3 h).not_gt (h2.trans hwm)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.trans_lt hxw⟩, fun h => absurd h (not_lt.mpr h2)⟩
  · obtain ⟨Dx, hx0, hxw, hwm, hMSW, -⟩ :=
      ranges_of_nonempty hR00 hIC50 hm hs hs1 hρ0 hσ hσ0 hDwt hDmut hne
    have hxD : Dx < D₀ := hxw.trans hD₀
    have hD₀0 : 0 < D₀ := hx0.trans hxD
    have hL : 0 < logb 2 (D₀ / Dx) - max (logb 2 (D₀ / Dmut)) 0 := by
      have h1 : 0 < logb 2 (D₀ / Dx) := logb_pos one_lt_two ((one_lt_div hx0).mpr hxD)
      have h2 : logb 2 (D₀ / Dmut) < logb 2 (D₀ / Dx) :=
        logb_lt_logb one_lt_two (div_pos hD₀0 (hx0.trans (hxw.trans hwm)))
          (div_lt_div_of_pos_left hD₀0 hx0 (hxw.trans hwm))
      exact sub_pos.mpr (max_lt h2 h1)
    have hpos : 0 < halfLife k₂ * (logb 2 (D₀ / Dx) - max (logb 2 (D₀ / Dmut)) 0) :=
      mul_pos (div_pos (log_pos one_lt_two) hk₂) hL
    rw [hMSW, volume_times_in_Ioo hk₁ hx0 (hxw.trans hwm) hxD,
      volume_times_in_Ioo hk₂ hx0 (hxw.trans hwm) hxD, ENNReal.ofReal_lt_ofReal_iff hpos]
    exact mul_lt_mul_of_pos_right hT hL
  · rw [hWGW, sInf_times_in_Ico hk₁ hDwt0 hD₀.le, sInf_times_in_Ico hk₂ hDwt0 hD₀.le]
    exact mul_lt_mul_of_pos_right hT (logb_pos one_lt_two ((one_lt_div hDwt0).mpr hD₀))

/-- **Window boundaries and times in the mutant selection window model.** Let `R00 > 1`,
`IC50 > 0`, `m > 0`, `0 < s < 1` and `ρ > 1`, with an unchanged slope (`σ = 0`) and
`1 < R00 * (1 - s)`. Write `R₀ D = wildTypeR0 R00 IC50 m D`, which is
`response R00 (-R00) IC50 m D`, and `R₀' D = mutantR0 R00 IC50 m s ρ 0 D`, which is
`response (R00 * (1 - s)) (-(R00 * (1 - s))) (ρ * IC50) (m * (1 + 0)) D`, for the basic
reproductive ratios of the wild type and of the resistant mutant at drug concentration `D`; and
let `Dwt = IC50 * (R00 - 1) ^ (1 / m)`, `Dmut = ρ * IC50 * (R00 * (1 - s) - 1) ^ (1 / m)` and
`Dx = IC50 * (s / (1 - s - ρ ^ (-m))) ^ (1 / m)`. Then:

1. the wild-type growth window is `Set.Ico 0 Dwt`;
2. the `D ≥ 0` with `1 < R₀' D` form `Set.Ico 0 Dmut`;
3. if `ρ ^ (-m) < 1 - s`, then for `D ≥ 0`, `R₀ D < R₀' D` if and only if `Dx < D`; if
   `1 - s ≤ ρ ^ (-m)`, then `R₀' D ≤ R₀ D` for every `D ≥ 0` and the mutant selection window is
   empty;
4. if `ρ ^ (-m) < 1 - s`, the mutant selection window is `Set.Ioo Dx Dmut`, which is nonempty if
   and only if `Dx < Dmut`;
5. under first-order elimination at half-life `T > 0`, with concentration `D₀ * 2 ^ (-t / T)` at
   time `t ≥ 0` after a dose `D₀`: if `ρ ^ (-m) < 1 - s`, `Dx < Dmut` and `D₀ ≥ Dmut`, the
   concentration lies in the mutant selection window for exactly the times `t ≥ 0` in
   `Set.Ioo (T * logb 2 (D₀ / Dmut)) (T * logb 2 (D₀ / Dx))`, a set of measure
   `T * logb 2 (Dmut / Dx)`, which does not depend on the dose; and if `D₀ ≥ Dwt`, it lies in the
   wild-type growth window for exactly the times `t > T * logb 2 (D₀ / Dwt)`.

Source: D. I. S. Rosenbloom, A. L. Hill, S. A. Rabi, R. F. Siliciano and M. A. Nowak, Nat. Med.
18 (2012), 1378–1385, Results ("Defining the mutant selection window", Equations 1–2 and
Figure 1; "The MSW explains therapy outcome patterns", Figure 2) and Methods ("Pharmacokinetics,
pharmacodynamics, and the mutant selection window"), for the model, the windows and first-order
elimination, under which the paper computes the times spent in the windows numerically. The
closed forms are elementary consequences of Equations 1–2 that the paper does not state. -/
theorem window_boundaries_and_times {R00 IC50 m s ρ Dwt Dmut Dx : ℝ} (hR00 : 1 < R00)
    (hIC50 : 0 < IC50) (hm : 0 < m) (hs : 0 < s) (hs1 : s < 1) (hρ : 1 < ρ)
    (hB : 1 < R00 * (1 - s)) (hDwt : Dwt = IC50 * (R00 - 1) ^ (1 / m))
    (hDmut : Dmut = ρ * IC50 * (R00 * (1 - s) - 1) ^ (1 / m))
    (hDx : Dx = IC50 * (s / (1 - s - ρ ^ (-m))) ^ (1 / m)) :
    wildTypeGrowthWindow R00 IC50 m = Ico 0 Dwt ∧
    {D | 0 ≤ D ∧ 1 < mutantR0 R00 IC50 m s ρ 0 D} = Ico 0 Dmut ∧
    (ρ ^ (-m) < 1 - s → ∀ D, 0 ≤ D →
      (wildTypeR0 R00 IC50 m D < mutantR0 R00 IC50 m s ρ 0 D ↔ Dx < D)) ∧
    (1 - s ≤ ρ ^ (-m) → (∀ D, 0 ≤ D → mutantR0 R00 IC50 m s ρ 0 D ≤ wildTypeR0 R00 IC50 m D) ∧
      mutantSelectionWindow R00 IC50 m s ρ 0 = ∅) ∧
    (ρ ^ (-m) < 1 - s → mutantSelectionWindow R00 IC50 m s ρ 0 = Ioo Dx Dmut ∧
      ((mutantSelectionWindow R00 IC50 m s ρ 0).Nonempty ↔ Dx < Dmut)) ∧
    (ρ ^ (-m) < 1 - s → Dx < Dmut → ∀ T D₀, 0 < T → Dmut ≤ D₀ →
      {t | 0 ≤ t ∧ D₀ * 2 ^ (-t / T) ∈ mutantSelectionWindow R00 IC50 m s ρ 0} =
          Ioo (T * logb 2 (D₀ / Dmut)) (T * logb 2 (D₀ / Dx)) ∧
        volume {t | 0 ≤ t ∧ D₀ * 2 ^ (-t / T) ∈ mutantSelectionWindow R00 IC50 m s ρ 0} =
          ENNReal.ofReal (T * logb 2 (Dmut / Dx))) ∧
    ∀ T D₀, 0 < T → Dwt ≤ D₀ →
      {t | 0 ≤ t ∧ D₀ * 2 ^ (-t / T) ∈ wildTypeGrowthWindow R00 IC50 m} =
        Ioi (T * logb 2 (D₀ / Dwt)) := by
  have hR0 : 0 < R00 := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hσ : (-1 : ℝ) < 0 := by norm_num
  have hn : m * (1 + 0) = m := by ring
  have hWGW : wildTypeGrowthWindow R00 IC50 m = Ico 0 Dwt :=
    hDwt ▸ wildTypeGrowthWindow_eq hR00 hIC50 hm
  have hDwt0 : 0 < Dwt := hDwt ▸ mul_pos hIC50 (rpow_pos_of_pos (by linarith) _)
  have hM : ∀ D, 0 ≤ D → (1 < mutantR0 R00 IC50 m s ρ 0 D ↔ D < Dmut) := fun D hD => by
    rw [one_lt_mutantR0_iff hR0 hIC50 hm hs1 hρ0 hσ hD, hn, hDmut]
    exact ⟨fun h => h.2, fun h => ⟨hB, h⟩⟩
  have hρm : 0 < ρ ^ m := rpow_pos_of_pos hρ0 m
  have hr : ρ ^ (-m) = (ρ ^ m)⁻¹ := rpow_neg hρ0.le m
  -- The crossing `Dx` when `ρ ^ (-m) < 1 - s`.
  have hcross : ρ ^ (-m) < 1 - s → 0 < Dx ∧
      mutantR0 R00 IC50 m s ρ 0 Dx = wildTypeR0 R00 IC50 m Dx := by
    intro hc
    have hc0 : 0 < 1 - s - ρ ^ (-m) := by linarith
    have hq : 0 < s / (1 - s - ρ ^ (-m)) := div_pos hs hc0
    have hx0 : 0 < Dx := hDx ▸ mul_pos hIC50 (rpow_pos_of_pos hq _)
    refine ⟨hx0, ?_⟩
    have hu : (Dx / IC50) ^ m = s / (1 - s - ρ ^ (-m)) := by
      rw [hDx, mul_div_cancel_left₀ _ hIC50.ne', ← rpow_mul hq.le, one_div_mul_cancel hm.ne',
        rpow_one]
    have hv : (Dx / (ρ * IC50)) ^ m = s / (1 - s - ρ ^ (-m)) * ρ ^ (-m) := by
      rw [mul_comm ρ IC50, ← div_div, div_rpow (div_pos hx0 hIC50).le hρ0.le, hu, hr,
        div_eq_mul_inv]
    rw [mutantR0_eq, wildTypeR0_eq (mul_pos hρ0 hIC50) hx0.le, hn, hv,
      wildTypeR0_eq hIC50 hx0.le, hu]
    have hr0 : 0 < ρ ^ (-m) := rpow_pos_of_pos hρ0 _
    field_simp
    ring
  have hMSWc : ρ ^ (-m) < 1 - s → mutantSelectionWindow R00 IC50 m s ρ 0 = Ioo Dx Dmut := by
    intro hc
    obtain ⟨hx0, hx⟩ := hcross hc
    have hC := fun D (hD : 0 ≤ D) =>
      wildTypeR0_lt_mutantR0_iff_of_crossing hR0 hIC50 hm hs hs1 hρ0 hσ le_rfl hx0 hx hD
    ext D
    simp only [mutantSelectionWindow, mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨hD, hlt, h1⟩
      exact ⟨(hC D hD).mp hlt, (hM D hD).mp h1⟩
    · rintro ⟨hxD, hDm⟩
      have hD : 0 ≤ D := hx0.le.trans hxD.le
      exact ⟨hD, (hC D hD).mpr hxD, (hM D hD).mpr hDm⟩
  refine ⟨hWGW, ?_, fun hc D hD => ?_, fun hc => ?_, fun hc => ?_, fun hc hxm T D₀ hT hD₀ => ?_,
    fun T D₀ hT hD₀ => ?_⟩
  · ext D
    simp only [mem_ofPred_eq, mem_Ico]
    exact ⟨fun ⟨hD, h⟩ => ⟨hD, (hM D hD).mp h⟩, fun ⟨hD, h⟩ => ⟨hD, (hM D hD).mpr h⟩⟩
  · obtain ⟨hx0, hx⟩ := hcross hc
    exact wildTypeR0_lt_mutantR0_iff_of_crossing hR0 hIC50 hm hs hs1 hρ0 hσ le_rfl hx0 hx hD
  · have hnone : ¬∃ D, 0 ≤ D ∧ wildTypeR0 R00 IC50 m D < mutantR0 R00 IC50 m s ρ 0 D := by
      rw [exists_fitter_iff hR0 hIC50 hm hs hs1 hρ0 hσ le_rfl]
      rintro (h | h)
      · exact lt_irrefl 0 h
      · have : ρ ^ m * (1 - s) ≤ 1 := by
          rw [hr] at hc
          calc ρ ^ m * (1 - s) ≤ ρ ^ m * (ρ ^ m)⁻¹ := mul_le_mul_of_nonneg_left hc hρm.le
            _ = 1 := mul_inv_cancel₀ hρm.ne'
        linarith
    refine ⟨fun D hD => not_lt.mp fun h => hnone ⟨D, hD, h⟩, ?_⟩
    exact eq_empty_of_forall_notMem fun D hD => hnone ⟨D, hD.1, hD.2.1⟩
  · exact ⟨hMSWc hc, by rw [hMSWc hc, nonempty_Ioo]⟩
  · obtain ⟨hx0, -⟩ := hcross hc
    have hMSW := hMSWc hc
    have hk : 0 < log 2 / T := div_pos (log_pos one_lt_two) hT
    have hset : {t | 0 ≤ t ∧ D₀ * 2 ^ (-t / T) ∈ mutantSelectionWindow R00 IC50 m s ρ 0} =
        Ioo (T * logb 2 (D₀ / Dmut)) (T * logb 2 (D₀ / Dx)) := by
      simp_rw [two_rpow_eq_amount, hMSW]
      rw [times_in_Ioo hk hx0 hxm hD₀, halfLife_log_two_div hT]
    refine ⟨hset, ?_⟩
    rw [hset, Real.volume_Ioo]
    congr 1
    have hD₀0 : 0 < D₀ := hx0.trans (hxm.trans_le hD₀)
    rw [logb_div hD₀0.ne' hx0.ne', logb_div hD₀0.ne' (hx0.trans hxm).ne',
      logb_div (hx0.trans hxm).ne' hx0.ne']
    ring
  · have hk : 0 < log 2 / T := div_pos (log_pos one_lt_two) hT
    simp_rw [two_rpow_eq_amount, hWGW]
    rw [times_in_Ico hk hDwt0 hD₀, halfLife_log_two_div hT]

end Domains.Biology.Biophysics.MutantSelectionWindow
