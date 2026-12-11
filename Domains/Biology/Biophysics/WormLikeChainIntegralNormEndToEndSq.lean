/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.WormLikeChainIntegralIntegralExpAbs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner


/-!
# Mean-square end-to-end distance of the worm-like chain

For a jointly measurable unit tangent field on a probability space with exponential
correlation on `[0, L]`, positive persistence length and nonnegative contour length,
`integral_norm_endToEnd_sq` evaluates the
expectation of the squared norm of the end-to-end vector. The proof uses the inner product
as a continuous bilinear map and Fubini's theorem for bounded integrands on finite measures,
then applies the double-integral identity.

## Main results

* `integral_norm_endToEnd_sq` gives the
  Kratky–Porod formula.

Sources: O. Kratky and G. Porod, "Röntgenuntersuchung gelöster Fadenmoleküle", Recl. Trav.
Chim. Pays-Bas 68 (1949) 1106–1122; the derivation as stated in A. Tokmakoff, *Concepts in
Biophysical Chemistry* (open textbook, University of Chicago), Section 9.2.
-/

@[expose] public section

namespace Domains.Biology.Biophysics.WormLikeChainIntegralNormEndToEndSq
open WantedExt.Biology.Biophysics.WormLikeChainWanted

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- **Mean-square end-to-end distance** (Kratky and Porod 1949). Let $(\Omega, P)$ be a
probability space and $u : \Omega \to \mathbb{R} \to \mathbb{R}^3$ a random tangent field that is
jointly measurable, has unit length $\|u\,\omega\,s\| = 1$ everywhere, and has correlation
$\mathbb{E}\,\langle u(s), u(s') \rangle = e^{-|s - s'|/\ell_p}$ for all $s, s' \in [0, L]$,
with $\ell_p > 0$ and $L \ge 0$. Then the end-to-end vector $R = \int_0^L u(s)\,ds$ satisfies
$\mathbb{E}\,\|R\|^2 = 2 \ell_p L - 2 \ell_p^2 (1 - e^{-L/\ell_p})$.

Source: Kratky and Porod (1949); Tokmakoff, Section 9.2. -/
public theorem integral_norm_endToEnd_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ℓp L : ℝ) (hℓp : 0 < ℓp) (hL : 0 ≤ L)
    (u : Ω → ℝ → EuclideanSpace ℝ (Fin 3)) (hmeas : Measurable (Function.uncurry u))
    (hunit : ∀ ω s, ‖u ω s‖ = 1)
    (hcorr : ∀ s ∈ Set.Icc 0 L, ∀ s' ∈ Set.Icc 0 L,
      ∫ ω, ⟪u ω s, u ω s'⟫ ∂P = Real.exp (-|s - s'| / ℓp)) :
    ∫ ω, ‖∫ s in (0 : ℝ)..L, u ω s‖ ^ 2 ∂P = meanSquareEndToEnd ℓp L := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have hu (ω : Ω) : Integrable (u ω) ν :=
    Integrable.of_bound hmeas.of_uncurry_left.stronglyMeasurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s ↦ (hunit ω s).le)
  have hm : Measurable (fun x : Ω × (ℝ × ℝ) ↦ ⟪u x.1 x.2.1, u x.1 x.2.2⟫) :=
    (hmeas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inner
      (hmeas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hi : Integrable (fun x : Ω × (ℝ × ℝ) ↦ ⟪u x.1 x.2.1, u x.1 x.2.2⟫)
      (P.prod (ν.prod ν)) :=
    Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        simpa only [hunit, one_mul] using norm_inner_le_norm (u x.1 x.2.1) (u x.1 x.2.2))
  have hsq (ω : Ω) : ‖∫ s, u ω s ∂ν‖ ^ 2 =
      ∫ z : ℝ × ℝ, ⟪u ω z.1, u ω z.2⟫ ∂ν.prod ν := by
    have hb := (integral_prod_bilin (innerSL ℝ) (hu ω) (hu ω)).symm
    change ⟪∫ s, u ω s ∂ν, ∫ s, u ω s ∂ν⟫ =
      ∫ z : ℝ × ℝ, ⟪u ω z.1, u ω z.2⟫ ∂ν.prod ν at hb
    simpa only [real_inner_self_eq_norm_sq] using hb
  have hc : (fun z : ℝ × ℝ ↦ ∫ ω, ⟪u ω z.1, u ω z.2⟫ ∂P) =ᵐ[ν.prod ν]
      (fun z ↦ Real.exp (-|z.1 - z.2| / ℓp)) := by
    have hmem : ∀ᵐ z : ℝ × ℝ ∂ν.prod ν, z ∈ Set.Ioc (0 : ℝ) L ×ˢ Set.Ioc (0 : ℝ) L := by
      dsimp only [ν]
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hmem] with z hz
    exact hcorr z.1 ⟨hz.1.1.le, hz.1.2⟩ z.2 ⟨hz.2.1.le, hz.2.2⟩
  have he : Integrable (fun z : ℝ × ℝ ↦ Real.exp (-|z.1 - z.2| / ℓp)) (ν.prod ν) :=
    hi.integral_prod_right.congr hc
  simp_rw [intervalIntegral.integral_of_le hL]
  change ∫ ω, ‖∫ s, u ω s ∂ν‖ ^ 2 ∂P = _
  calc
    ∫ ω, ‖∫ s, u ω s ∂ν‖ ^ 2 ∂P =
        ∫ ω, ∫ z : ℝ × ℝ, ⟪u ω z.1, u ω z.2⟫ ∂ν.prod ν ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall hsq)
    _ = ∫ z : ℝ × ℝ, ∫ ω, ⟪u ω z.1, u ω z.2⟫ ∂P ∂ν.prod ν :=
      integral_integral_swap hi
    _ = ∫ z : ℝ × ℝ, Real.exp (-|z.1 - z.2| / ℓp) ∂ν.prod ν := integral_congr_ae hc
    _ = ∫ s, ∫ s', Real.exp (-|s - s'| / ℓp) ∂ν ∂ν := integral_prod _ he
    _ = meanSquareEndToEnd ℓp L := by
      simpa only [intervalIntegral.integral_of_le hL] using
        integral_integral_exp_abs ℓp L hℓp hL

end Domains.Biology.Biophysics.WormLikeChainIntegralNormEndToEndSq
