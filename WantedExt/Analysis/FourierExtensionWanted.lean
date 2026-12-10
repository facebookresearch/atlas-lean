/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.MeasureTheory.Measure.Hausdorff

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff Manifold

namespace MathlibExt.Analysis.FourierExtensionWanted

/-- **Fourier extension operator for a compact smooth hypersurface.** Let `d ≥ 2`,
let `ι : M → ℝ^d` be a smooth embedding of a `(d - 1)`-dimensional manifold `M` into
Euclidean space `ℝ^d`, with compact image `S = Set.range ι`. For the finite smooth
surface measure `σ = β dH^{d-1}|_S`,
construct the operator `E_S` with the pointwise defining formula
`E_S g(x) = ∫ g(ξ) exp(2π i ⟪x, ξ⟫) dσ(ξ)` for every `σ`-integrable `g`.
This is also called the adjoint Fourier restriction operator.

The smooth embedding has a `(d - 1)`-dimensional model with corners, allowing
boundary. The density is nonnegative on `S`, smooth and compactly supported
in its manifold coordinates. Inputs are integrable ambient representatives
of functions on `S`; the defining integral is independent of the choice of
`σ`-almost-everywhere representative. Hausdorff measure uses Mathlib's
normalization, whose fixed factor can be absorbed into the density.

Sources: E. M. Stein, *Harmonic Analysis* (1993), Ch. IX, §2, pp. 386–390,
https://doi.org/10.1515/9781400883929. -/
public def_wanted fourierExtension {d : ℕ} (_hd : 2 ≤ d)
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (d - 1))) H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (ι : M → EuclideanSpace ℝ (Fin d))
    (_hι : Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ ι)
    (_hS : IsCompact (Set.range ι))
    (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (_hβ_nonneg : ∀ ξ ∈ Set.range ι, 0 ≤ β ξ)
    (_hβ_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (β ∘ ι))
    (_hβ_support : HasCompactSupport (β ∘ ι))
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ]
    (_hσ : σ = ((Measure.hausdorffMeasure ((d - 1 : ℕ) : ℝ)).restrict
      (Set.range ι)).withDensity (fun ξ ↦ ENNReal.ofReal (β ξ))) :
    { E : { g : EuclideanSpace ℝ (Fin d) → ℂ // Integrable g σ } →
        EuclideanSpace ℝ (Fin d) → ℂ //
      ∀ (g : { g : EuclideanSpace ℝ (Fin d) → ℂ // Integrable g σ })
        (x : EuclideanSpace ℝ (Fin d)),
        E g x = ∫ ξ, g.1 ξ * Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) ∂σ }

end MathlibExt.Analysis.FourierExtensionWanted
