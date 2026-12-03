/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.Universality.KestenAssembly
public import MathlibExt.Probability.Percolation.Universality.BXPAllAspect
public import PhyslibExt.StatisticalMechanics.RandomCluster.CriticalPoint.BXPMinimalHyp
public import MathlibExt.Probability.Percolation.TwoDimensional.KestenCrossingDecay

/-!
# Kesten's theorem from the box-crossing property

Assembly of Kesten's theorem `p_c = 1/2` for bond percolation on `ℤ²` from the box-crossing property
at `p = 1/2`.

## i. Overview

The headlines are conditional. `kbw_kesten_bxp_supplied` and `kbw_kesten_no_percolation_supplied`
take the RSW seeds (`hseed`, `h2box`, `hband`, `hrefl`), positive association `hpa`, measurability
and further supplied inputs. `kbw_kesten_square_faithful` gives `criticalProbability 2 = 1/2` from
`hpa`, measurability, `h2box` and the input `hCorLowerBound : BXP → no percolation at 1/2`.
`kbw_criticalProbability_le_half_square_faithful` (`p_c ≤ 1/2`) needs only measurability hypotheses.
The tautological `kbw_halfMeasure_eq_rba` (`halfMeasure = halfMeasure`) was deleted.

## ii. Key results

- `kbw_criticalProbability_le_half_square_faithful`: `p_c ≤ 1/2` (measurability hypotheses only).
- `kbw_kesten_square_faithful`: `p_c = 1/2`, conditional on `hpa`, `h2box` and `hCorLowerBound`.

## iii. Table of contents

- A. Kesten's theorem

## iv. References

* H. Kesten, *The critical probability of bond percolation on the square lattice equals 1/2*, Comm.
  Math. Phys. 74 (1980).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace StatMech

namespace Universality

open StatMech.Lattice StatMech.RSW.Box

/-! ## A. Kesten's theorem -/

lemma kbw_kesten_bxp_supplied
    {R : ConfigSpace (Sym2 (Site 2)) → ConfigSpace (Sym2 (Site 2))}
    {boxFam : ℕ → Set (ConfigSpace (Sym2 (Site 2)))}
    (hpa : PositivelyAssociated halfMeasure)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hmeas2box : ∀ n : ℤ, 0 < n →
      MeasurableSet (horizontalCrossingEvent 0 (2 * n) 0 n))
    (hmeasband : ∀ n : ℤ, 0 < n →
      MeasurableSet (verticalCrossingEvent 0 n 0 n))
    (hmeasGenH : ∀ a b : ℤ, 0 < a → 0 < b →
      MeasurableSet (horizontalCrossingEvent 0 a 0 b))
    (hmeasGenV : ∀ a b : ℤ, 0 < a → 0 < b →
      MeasurableSet (verticalCrossingEvent 0 a 0 b))
    (hseed : ∀ n : ℤ, 0 < n → β ≤ rai_cross halfMeasure n 1)
    (h2box : ∀ n : ℤ, 0 < n →
      γ ≤ halfMeasure.real (horizontalCrossingEvent 0 (2 * n) 0 n))
    (hband : ∀ n : ℤ, 0 < n →
      (1 : ℝ) / 2 ≤ halfMeasure.real (verticalCrossingEvent 0 n 0 n))
    (hrefl : ∀ (k0 : ℕ), 2 ≤ k0 → ∀ n : ℤ, 0 < n →
      halfMeasure.real (verticalCrossingEvent 0 n 0 ((k0 : ℤ) * n))
        = halfMeasure.real (horizontalCrossingEvent 0 ((k0 : ℤ) * n) 0 n))
    (hCorLowerBound : BoxCrossingProperty halfMeasure 2 →
        percolationProbability 2 (2⁻¹ : ℝ≥0) half_le_one = 0)
    (hHm : ∀ n, MeasurableSet (boxFam n))
    (hRmeas : Measurable R) (hRpres : Measure.map R halfMeasure = halfMeasure)
    (hdich : ∀ n, (boxFam n)ᶜ = (R ∘ dualConfig) ⁻¹' (boxFam n))
    (hSharpThreshold : ∀ (p : ℝ≥0) (hp : p ≤ 1), (p : ℝ) < criticalProbability 2 →
        Tendsto (fun n => (bernoulliProductMeasure p hp).real (boxFam n)) atTop (𝓝 0)) :
    criticalProbability 2 = 1 / 2 :=
  criticalProbability_eq_half_of_selfDualAssembly (ρ := 2) (R := R) (boxFam := boxFam)
    (StatMech.Universality.bxa_boxCrossingProperty_all hpa hβ hγ hmeas2box hmeasband hmeasGenH
      hmeasGenV
      hseed h2box hband hrefl 2 (by norm_num))
    hCorLowerBound hHm hRmeas hRpres hdich hSharpThreshold

/-- The critical probability of Bernoulli bond percolation on `ℤ²` is at most `1/2`, provided that
  the horizontal crossing events of the rectangles `[0, a] × [0, b]` (`a, b > 0`), the vertical
  crossing events of the face rectangles `[0, n - 1] × [-1, n]` and the horizontal crossing events
  of the rectangles `[-1, n] × [0, n - 1]` (`n > 0`) are measurable. -/
lemma kbw_criticalProbability_le_half_square_faithful
    (hmeasGenH : ∀ a b : ℤ, 0 < a → 0 < b →
      MeasurableSet (horizontalCrossingEvent 0 a 0 b))
    (hmeasFace : ∀ n : ℤ, 0 < n → MeasurableSet (crr_FaceRectVerticalEvent n))
    (hmeasThin : ∀ n : ℤ, 0 < n →
      MeasurableSet (horizontalCrossingEvent (-1) n 0 (n - 1))) :
    criticalProbability 2 ≤ 1 / 2 := by
  let boxFam : ℕ → Set (ConfigSpace (Sym2 (Site 2))) := fun n =>
    horizontalCrossingEvent 0 ((n + 1 : ℕ) : ℤ) 0 ((n + 1 : ℕ) : ℤ)
  have hbalance : ∀ n : ℕ, (1 : ℝ) / 2 ≤ halfMeasure.real (boxFam n) := by
    intro n
    have hn : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by positivity
    exact crr_square_half ((n + 1 : ℕ) : ℤ) hn
      (hmeasGenH _ _ hn hn) (hmeasFace _ hn) (hmeasThin _ hn)
  by_contra hgt
  rw [not_le] at hgt
  have hlt : ((2⁻¹ : ℝ≥0) : ℝ) < criticalProbability 2 := by
    norm_num
    exact hgt
  have hT := (TwoDim.kcd_horizontal_sharpThreshold
    (2⁻¹ : ℝ≥0) half_le_one hlt).comp (tendsto_add_atTop_nat 1)
  have hlimge : (1 / 2 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hT
      (Filter.Eventually.of_forall hbalance)
  norm_num at hlimge

/-- Kesten's theorem `p_c = 1/2` for Bernoulli bond percolation on `ℤ²`, under four assumptions on
  the measure `ℙ_{1/2}` at `p = 1/2`: it is positively associated; the horizontal and vertical
  crossing events of the rectangles `[0, a] × [0, b]` (`a, b > 0`), the vertical crossing events of
  the face rectangles `[0, n - 1] × [-1, n]` and the horizontal crossing events of the rectangles
  `[-1, n] × [0, n - 1]` (`n > 0`) are measurable; the rectangle `[0, 2n] × [0, n]` has an open
  left–right crossing with probability at least `1/8` for every `n > 0`; and the box-crossing
  property for aspect ratio `2` implies that there is no percolation at `p = 1/2`. -/
lemma kbw_kesten_square_faithful
    (hpa : PositivelyAssociated halfMeasure)
    (hmeasGenH : ∀ a b : ℤ, 0 < a → 0 < b →
      MeasurableSet (horizontalCrossingEvent 0 a 0 b))
    (hmeasGenV : ∀ a b : ℤ, 0 < a → 0 < b →
      MeasurableSet (verticalCrossingEvent 0 a 0 b))
    (hmeasFace : ∀ n : ℤ, 0 < n → MeasurableSet (crr_FaceRectVerticalEvent n))
    (hmeasThin : ∀ n : ℤ, 0 < n →
      MeasurableSet (horizontalCrossingEvent (-1) n 0 (n - 1)))
    (h2box : ∀ n : ℤ, 0 < n →
      (1 : ℝ) / 8 ≤ halfMeasure.real
        (horizontalCrossingEvent 0 (2 * n) 0 n))
    (hCorLowerBound : BoxCrossingProperty halfMeasure 2 →
      percolationProbability 2 (2⁻¹ : ℝ≥0) half_le_one = 0)
    : criticalProbability 2 = 1 / 2 := by
  have hbxp : BoxCrossingProperty halfMeasure 2 :=
    StatMech.Universality.bmh_boxCrossingProperty_selfDual_faithful hpa hmeasGenH hmeasGenV
      hmeasFace
      hmeasThin h2box
      2 (by norm_num)
  have hge : (1 : ℝ) / 2 ≤ criticalProbability 2 :=
    half_le_criticalProbability_of_subcritical (hCorLowerBound hbxp)
  have hle : criticalProbability 2 ≤ (1 : ℝ) / 2 :=
    kbw_criticalProbability_le_half_square_faithful hmeasGenH hmeasFace hmeasThin
  linarith

lemma kbw_kesten_no_percolation_supplied
    {R : ConfigSpace (Sym2 (Site 2)) → ConfigSpace (Sym2 (Site 2))}
    {boxFam : ℕ → Set (ConfigSpace (Sym2 (Site 2)))}
    (hpa : PositivelyAssociated halfMeasure)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hmeas2box : ∀ n : ℤ, 0 < n →
      MeasurableSet (horizontalCrossingEvent 0 (2 * n) 0 n))
    (hmeasband : ∀ n : ℤ, 0 < n →
      MeasurableSet (verticalCrossingEvent 0 n 0 n))
    (hmeasGenH : ∀ a b : ℤ, 0 < a → 0 < b →
      MeasurableSet (horizontalCrossingEvent 0 a 0 b))
    (hmeasGenV : ∀ a b : ℤ, 0 < a → 0 < b →
      MeasurableSet (verticalCrossingEvent 0 a 0 b))
    (hseed : ∀ n : ℤ, 0 < n → β ≤ rai_cross halfMeasure n 1)
    (h2box : ∀ n : ℤ, 0 < n →
      γ ≤ halfMeasure.real (horizontalCrossingEvent 0 (2 * n) 0 n))
    (hband : ∀ n : ℤ, 0 < n →
      (1 : ℝ) / 2 ≤ halfMeasure.real (verticalCrossingEvent 0 n 0 n))
    (hrefl : ∀ (k0 : ℕ), 2 ≤ k0 → ∀ n : ℤ, 0 < n →
      halfMeasure.real (verticalCrossingEvent 0 n 0 ((k0 : ℤ) * n))
        = halfMeasure.real (horizontalCrossingEvent 0 ((k0 : ℤ) * n) 0 n))
    (hCorLowerBound : BoxCrossingProperty halfMeasure 2 →
        percolationProbability 2 (2⁻¹ : ℝ≥0) half_le_one = 0)
    (hHm : ∀ n, MeasurableSet (boxFam n))
    (hRmeas : Measurable R) (hRpres : Measure.map R halfMeasure = halfMeasure)
    (hdich : ∀ n, (boxFam n)ᶜ = (R ∘ dualConfig) ⁻¹' (boxFam n))
    (hSharpThreshold : ∀ (p : ℝ≥0) (hp : p ≤ 1), (p : ℝ) < criticalProbability 2 →
        Tendsto (fun n => (bernoulliProductMeasure p hp).real (boxFam n)) atTop (𝓝 0)) :
    criticalProbability 2 = 1 / 2 ∧
      percolationProbability 2 (2⁻¹ : ℝ≥0) half_le_one = 0 := by
  have hbxp : BoxCrossingProperty halfMeasure 2 :=
    StatMech.Universality.bxa_boxCrossingProperty_all hpa hβ hγ hmeas2box hmeasband hmeasGenH
      hmeasGenV
      hseed h2box hband hrefl 2 (by norm_num)
  exact no_percolation_at_pc_of_selfDualAssembly (ρ := 2) (R := R) (boxFam := boxFam)
    hbxp hCorLowerBound hHm hRmeas hRpres hdich hSharpThreshold

end Universality

end StatMech
