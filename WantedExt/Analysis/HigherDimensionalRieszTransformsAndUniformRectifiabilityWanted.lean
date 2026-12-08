/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/RieszQuantitative.lean` in openai/math,
revision `3344da59991ed94f9ba711217b29c1d760badfa6` (the abbreviation `Ambient` and the
definitions `kernel`, `truncated`, `ADRegularWithConstant`, `RieszL2BoundedWithConstant` and
`BallImageConclusion`, adapted here as `Ambient`, `rieszKernel`, `truncatedRieszTransform`,
`AhlforsRegular`, `RieszTransformsBounded` and `HasBigPiecesOfLipschitzImages`).
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Batteries.Util.ProofWanted

open MeasureTheory
open scoped ENNReal NNReal

namespace MathlibExt.Analysis.HigherDimensionalRieszTransformsAndUniformRectifiabilityWanted

/-- The ambient Euclidean space `ℝᵈ`. -/
abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The `n`-dimensional Hausdorff measure on `ℝᵈ` restricted to `E`. -/
noncomputable def hausdorffOn (d n : ℕ) (E : Set (Ambient d)) : Measure (Ambient d) :=
  (Measure.hausdorffMeasure (n : ℝ)).restrict E

/-- `E` is `n`-Ahlfors regular for `hausdorffOn d n E`: its diameter is positive and some `C ≥ 1`
gives `C⁻¹ rⁿ ≤ hausdorffOn d n E (ball x r) ≤ C rⁿ` for every `x ∈ E` and every
`0 < r ≤ diam E`. `E` is not required to be closed. -/
def AhlforsRegular (d n : ℕ) (E : Set (Ambient d)) : Prop :=
  0 < Metric.ediam E ∧ ∃ C : ℝ≥0, 1 ≤ C ∧
    ∀ x ∈ E, ∀ r : ℝ≥0, 0 < r → (r : ℝ≥0∞) ≤ Metric.ediam E →
      (C : ℝ≥0∞)⁻¹ * (r : ℝ≥0∞) ^ n ≤
          hausdorffOn d n E (Metric.ball x (r : ℝ)) ∧
        hausdorffOn d n E (Metric.ball x (r : ℝ)) ≤
          (C : ℝ≥0∞) * (r : ℝ≥0∞) ^ n

/-- The `n`-dimensional Riesz kernel `(x - y) / ‖x - y‖ ^ (n + 1)`, which is `0` at `x = y`. -/
noncomputable def rieszKernel (d n : ℕ) (x y : Ambient d) : Ambient d :=
  (‖x - y‖ ^ (n + 1))⁻¹ • (x - y)

/-- The `ε`-truncated Riesz transform of `f` at `x`: the Bochner integral of
`f y • rieszKernel d n x y` over `ε < dist x y` against `hausdorffOn d n E`, which is `0` when
the integrand is not integrable. -/
noncomputable def truncatedRieszTransform (d n : ℕ) (E : Set (Ambient d))
    (ε : ℝ) (f : Ambient d → ℝ) (x : Ambient d) : Ambient d :=
  ∫ y in {y | ε < dist x y}, f y • rieszKernel d n x y ∂hausdorffOn d n E

/-- The truncated Riesz transforms are bounded on `L²(hausdorffOn d n E)` uniformly in the
truncation: one constant `C` gives, for every `ε > 0` and every real `f` in `L²`, that the
transform is in `L²` with `L²` norm at most `C` times that of `f`. -/
def RieszTransformsBounded (d n : ℕ) (E : Set (Ambient d)) : Prop :=
  ∃ C : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∀ f : Ambient d → ℝ,
    MemLp f 2 (hausdorffOn d n E) →
      MemLp (truncatedRieszTransform d n E ε f) 2 (hausdorffOn d n E) ∧
      eLpNorm (truncatedRieszTransform d n E ε f) 2 (hausdorffOn d n E) ≤
        (C : ℝ≥0∞) * eLpNorm f 2 (hausdorffOn d n E)

/-- `E` has big pieces of Lipschitz images: some `θ, M > 0` give, for every `x ∈ E` and every
`0 < r ≤ diam E`, an `M`-Lipschitz map `g` from the radius-`r` ball about `0` in `ℝⁿ` to `ℝᵈ`
with `θ rⁿ ≤ hausdorffOn d n E (ball x r ∩ range g)`. -/
def HasBigPiecesOfLipschitzImages (d n : ℕ) (E : Set (Ambient d)) : Prop :=
  ∃ θ M : ℝ≥0, 0 < θ ∧ 0 < M ∧
    ∀ x ∈ E, ∀ r : ℝ≥0, 0 < r → (r : ℝ≥0∞) ≤ Metric.ediam E →
      ∃ g : Metric.ball (0 : Ambient n) (r : ℝ) → Ambient d, LipschitzWith M g ∧
        (θ : ℝ≥0∞) * (r : ℝ≥0∞) ^ n ≤
          hausdorffOn d n E
            (Metric.ball x (r : ℝ) ∩ Set.range g)

/-- Uniform rectifiability as encoded here: `AhlforsRegular` together with
`HasBigPiecesOfLipschitzImages`. -/
def UniformlyRectifiable (d n : ℕ) (E : Set (Ambient d)) : Prop :=
  AhlforsRegular d n E ∧ HasBigPiecesOfLipschitzImages d n E

/-- The David–Semmes problem for `0 < n < d`, `n ≠ d - 1`, as a statement: every `n`-Ahlfors
regular `E ⊆ ℝᵈ` whose truncated Riesz transforms are uniformly `L²`-bounded is
`UniformlyRectifiable`. -/
def statement : Prop :=
  ∀ (d n : ℕ) (E : Set (Ambient d)),
      0 < n → n < d → n ≠ d - 1 →
      AhlforsRegular d n E →
      RieszTransformsBounded d n E →
      UniformlyRectifiable d n E

/--
`statement` in full, as a statement: for all `d` and `n` with `0 < n < d` and `n ≠ d - 1`, every
`E ⊆ ℝᵈ` that is `n`-Ahlfors regular for `hausdorffOn d n E` (the `n`-dimensional Hausdorff measure
restricted to `E`; `AhlforsRegular d n E`) and whose `ε`-truncated Riesz transforms, with kernel
`(x - y) / ‖x - y‖ ^ (n + 1)`, are bounded on `L²(hausdorffOn d n E)` uniformly in `ε > 0`
(`RieszTransformsBounded d n E`) is `UniformlyRectifiable d n E`: `AhlforsRegular d n E` together
with `HasBigPiecesOfLipschitzImages d n E` (some `θ, M > 0` such that for every `x ∈ E` and
`0 < r ≤ diam E` some `M`-Lipschitz map `g` from the radius-`r` ball about `0` in `ℝⁿ` has
`θ rⁿ ≤ hausdorffOn d n E (ball x r ∩ range g)`).

Dąbrowski (2022, §1) writes: "The famous David–Semmes problem asks whether the L² boundedness of a
single SIO, the Riesz transform, is already sufficient for uniform rectifiability. It was shown that
the answer is affirmative for n = 1 in [43], for n = d − 1 in [46], and the problem is open for
other n." There [43] is Mattila, Melnikov and Verdera (1996) and [46] is Nazarov, Tolsa and Volberg
(2014). OpenAI's preprint "Riesz transforms and uniform rectifiability in higher codimension"
(OpenAI Math Release, 24 September 2026; unrefereed) claims a proof for `d ≥ 4` and `2 ≤ n ≤ d - 2`,
stating in its abstract that this "gives a positive answer to the David-Semmes Riesz-transform
question".

Source: G. David and S. Semmes, Singular integrals and rectifiable sets in ℝⁿ: au-delà des graphes
lipschitziens, Astérisque 193 (1991), http://www.numdam.org/item?id=AST_1991__193__1_0; P. Mattila,
M. S. Melnikov and J. Verdera, The Cauchy integral, analytic capacity, and uniform rectifiability,
Ann. of Math. (2) 144(1) (1996), 127–136, https://doi.org/10.2307/2118585; F. Nazarov, X. Tolsa and
A. Volberg, On the uniform rectifiability of AD-regular measures with bounded Riesz transform
operator: the case of codimension 1, Acta Math. 213(2) (2014), 237–321,
https://doi.org/10.1007/s11511-014-0120-7; D. Dąbrowski, Cones, rectifiability, and singular
integral operators, Rev. Mat. Iberoam. 38(4) (2022), 1287–1334, §1,
https://doi.org/10.4171/RMI/1301.
-/
theorem_wanted statement_holds : statement

end MathlibExt.Analysis.HigherDimensionalRieszTransformsAndUniformRectifiabilityWanted
