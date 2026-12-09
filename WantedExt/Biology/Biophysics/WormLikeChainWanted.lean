/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Mean-square end-to-end distance of the worm-like chain (Kratky–Porod)

A worm-like chain of contour length `L_C > 0` has unit tangents `u(s)`, `0 ≤ s ≤ L_C`, whose
correlation decays exponentially with the persistence length `ℓ_p > 0`:
`⟨u(s) · u(s')⟩ = e^{-|s - s'|/ℓ_p}`. Its end-to-end vector is `R = ∫_0^{L_C} u(s) ds`, and the
Kratky–Porod result is

  `⟨R²⟩ = 2 ℓ_p L_C - 2 ℓ_p² (1 - e^{-L_C/ℓ_p})`,

so that `⟨R²⟩ ≈ L_C²` (a rigid rod) when `L_C ≪ ℓ_p` and `⟨R²⟩ ≈ 2 ℓ_p L_C` (a random coil) when
`L_C ≫ ℓ_p`. The formula is the double integral of the correlation, by linearity of
expectation. The secondary source prints the integrand as `e^{-(s - s')/ℓ_p}`, without the
absolute value; the formula holds only with `|s - s'|`, which is used in
`Domains.Biology.Biophysics.WormLikeChainIntegralNormEndToEndSq`.

Sources: O. Kratky and G. Porod, "Röntgenuntersuchung gelöster Fadenmoleküle", Recl. Trav.
Chim. Pays-Bas 68 (1949) 1106–1122; the derivation as stated in A. Tokmakoff, *Concepts in
Biophysical Chemistry* (open textbook, University of Chicago), Section 9.2.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Notation
public import Domains.Biology.Biophysics.WormLikeChainIntegralIntegralExpAbs
public import Domains.Biology.Biophysics.WormLikeChainIntegralNormEndToEndSq

@[expose] public section

namespace WantedExt.Biology.Biophysics.WormLikeChainWanted

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- **Rod and coil limits** (Kratky and Porod 1949). For `ℓ_p > 0`:
`⟨R²⟩ / L² → 1` as `L → 0⁺` (rigid rod), and `⟨R²⟩ / (2 ℓ_p L) → 1` as `L → ∞`
(random coil), where `⟨R²⟩ = meanSquareEndToEnd ℓ_p L`.

Source: Kratky and Porod (1949); Tokmakoff, Section 9.2. -/
theorem_wanted tendsto_meanSquareEndToEnd (ℓp : ℝ) (hℓp : 0 < ℓp) :
    Tendsto (fun L => meanSquareEndToEnd ℓp L / L ^ 2) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun L => meanSquareEndToEnd ℓp L / (2 * ℓp * L)) atTop (𝓝 1)

end WantedExt.Biology.Biophysics.WormLikeChainWanted
