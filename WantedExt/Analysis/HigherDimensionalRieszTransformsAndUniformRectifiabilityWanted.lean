/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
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

/-- The target: for `0 < n < d` with `n ≠ d - 1`, every `n`-Ahlfors regular `E ⊆ ℝᵈ` whose
truncated Riesz transforms are uniformly `L²`-bounded is `UniformlyRectifiable`. -/
def statement : Prop :=
  ∀ (d n : ℕ) (E : Set (Ambient d)),
      0 < n → n < d → n ≠ d - 1 →
      AhlforsRegular d n E →
      RieszTransformsBounded d n E →
      UniformlyRectifiable d n E

/--
Claimed to hold (unrefereed): Target: all 0<n<d, n != d-1, E n-Ahlfors regular for H^n|E with uniformly
L^2-bounded hard truncations => E has big pieces of Lipschitz images. OpenAI Lean covers d>=4,
2<=n<=d-2 for regular measures with the same kernel, truncation and Lipschitz-ball-image
conclusion (mu = H^n|E, support = closure of E, same diameter). The n=1 case is classical by the
Menger-curvature method; Tolsa, arXiv:2509.26547v1, Introduction, explicitly records its
affirmative resolution. The replayed RieszQuantitative statement (d>=4, 2<=n<=d-2, any regular
ADR measure with Riesz L^2 bound, conclusion big Lipschitz ball images at every x in the support
and admissible r) applied to mu = H^n|E gives the target for 2<=n<=d-2 including unbounded E;
n=1 is known. Not in the Zenodo 189-config scope; the cited nealmcb replay covers it. The
higher-codimension conclusion here relies on formal replay rather than an expert certification
of the manuscript. This records only the registered targets as reported, unrefereed. Retained
companion definitions are not promoted to proved or wanted assertions; no external proof was
replayed or imported by this migration. Source: OpenAI, "Riesz transforms and uniform
rectifiability in higher codimension" (Sep 24 2026),
https://github.com/openai/math/blob/main/preprints/Riesz-transforms-and-uniform-rectifiability-in-higher-codimension-September-24-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/RieszQuantitative.json (solution module
OAI.Analysis.RieszRectifiability.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
Xavier Tolsa, Riesz transforms and the BAUPP and BWGL criteria for uniform rectifiability
(2025), Introduction, https://arxiv.org/html/2509.26547v1. Moved from
`OpenConjectures/Analysis/HigherDimensionalRieszTransformsAndUniformRectifiability`.
-/
theorem_wanted statement_holds : statement

end MathlibExt.Analysis.HigherDimensionalRieszTransformsAndUniformRectifiabilityWanted
