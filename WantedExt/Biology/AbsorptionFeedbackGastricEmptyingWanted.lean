/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace WantedExt.Biology.AbsorptionFeedbackGastricEmptyingWanted

open MeasureTheory

/-- The stomach nutrient-mass trajectory `StomN` under discontinuous absorption feedback
is defined by `StomN 0 = StomN0`, absolute continuity on every interval `[0, T]` with
`T ≥ 0`, and `StomN' t = -γ(t) * StomN t` for Lebesgue-almost every `t ≥ 0`, where
`γ(t) = 0` if `A t > Amax` and `γ(t) = γ0` otherwise, including equality.
The supplied inputs satisfy `Amax > 0`, `StomN0 ≥ 0`, `γ0 ≥ 0`, and measurability
and nonnegativity of `A` on `[0, ∞)`. The source absorption formula is recorded as
`A t = ∫ z in 0..L, Ka * SI_N z t`, with `L, Ka > 0` and, at every `t ≥ 0`,
`SI_N` integrable and nonnegative on `[0, L]`. No intestinal evolution equation is
imposed. Time-dependent functions are represented on `ℝ`; their values at negative
times are unrestricted. The feedback law uses the discontinuous switch, without
the smooth approximation in Eq. (8).

Source: T. E. Moxon, P. Nimmegeers, D. Telen, P. J. Fryer, J. Van Impe and
S. Bakalis, "Effect of chyme viscosity and nutrient feedback mechanism on gastric
emptying", Chemical Engineering Science 171 (2017), 318–330, published version,
section 2, Eqs. (1)–(2) and (6)–(7), https://doi.org/10.1016/j.ces.2017.05.048. -/
public def_wanted stomach_nutrient_mass
    (Amax StomN0 γ0 L Ka : ℝ) (A : ℝ → ℝ) (SI_N : ℝ → ℝ → ℝ)
    (hAmax : 0 < Amax) (hStomN0 : 0 ≤ StomN0) (hγ0 : 0 ≤ γ0)
    (hL : 0 < L) (hKa : 0 < Ka)
    (hAMeasurable : Measurable (fun t : Set.Ici (0 : ℝ) ↦ A t))
    (hANonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ A t)
    (hSIIntegrable : ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun z ↦ SI_N z t) (Set.Icc 0 L))
    (hSINonneg : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ Set.Icc 0 L, 0 ≤ SI_N z t)
    (hAbsorption : ∀ t : ℝ, 0 ≤ t → A t = ∫ z in 0..L, Ka * SI_N z t) :
    {StomN : ℝ → ℝ //
      StomN 0 = StomN0 ∧
      (∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval StomN 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
        HasDerivAt StomN (-(if Amax < A t then 0 else γ0) * StomN t) t}

end WantedExt.Biology.AbsorptionFeedbackGastricEmptyingWanted
