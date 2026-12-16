/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# The ℓ² decoupling constant for a frequency neighborhood

For the truncated paraboloid in $\mathbb{R}^d$, its open $\delta$-neighborhood and a finite cover
of that neighborhood by canonical caps, this module defines the $\ell^2(L^p)$ decoupling
constant: the infimum of the positive constants $D$ with
$\|f\|_p \le D (\sum_\theta \|f_\theta\|_p^2)^{1/2}$ for every Schwartz function $f$ whose Fourier
transform is supported in the neighborhood.

## Main definitions

* `truncatedParaboloid`, `frequencyNeighborhood`, `canonicalCap` and `fourierPiece`: the
  paraboloid, its neighborhood, the caps and the Fourier pieces, kept undocumented as in `main`.
* `ell2DecouplingConstant`: the decoupling constant, as an extended nonnegative real.

## Implementation notes

The constant is the infimum itself, so its defining equation holds by definition. The hypotheses
on $d$, $\delta$, $p$ and the cover are part of the statement, and the definition does not need
them.

## References

* [J. Bourgain and C. Demeter, *The proof of the $l^2$ decoupling conjecture* (§1, p. 1;
  Remark 5.2, p. 20)][bourgain2015decoupling]
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal FourierTransform

namespace MathlibExt.Analysis.Ell2DecouplingConstantWanted

-- The truncated paraboloid `{(ξ, ‖ξ‖²) : ξ ∈ [-1/2, 1/2]^(d-1)}` in `ℝᵈ`.
@[nolint docBlame]
noncomputable def truncatedParaboloid (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ ξ : EuclideanSpace ℝ (Fin (d - 1)),
    (∀ i, ξ i ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2)) ∧
      ∀ i : Fin d, x i = if h : i.val < d - 1 then ξ ⟨i.val, h⟩ else ‖ξ‖ ^ 2}

-- The open `δ`-neighborhood of the truncated paraboloid.
@[nolint docBlame]
noncomputable def frequencyNeighborhood (d : ℕ) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.thickening δ (truncatedParaboloid d)

-- The part of the neighborhood above the closed cube of side `√δ` centred at `a`.
@[nolint docBlame]
noncomputable def canonicalCap (d : ℕ) (δ : ℝ)
    (a : EuclideanSpace ℝ (Fin (d - 1))) : Set (EuclideanSpace ℝ (Fin d)) :=
  frequencyNeighborhood d δ ∩
    {x | ∀ i : Fin (d - 1),
      |x (Fin.castLE (Nat.sub_le d 1) i) - a i| ≤ Real.sqrt δ / 2}

-- The Fourier piece `𝓕⁻ (1θ · 𝓕 f)` of a Schwartz function `f` on a set `θ`.
@[nolint docBlame]
noncomputable def fourierPiece (d : ℕ) (θ : Set (EuclideanSpace ℝ (Fin d)))
    (f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  𝓕⁻ (θ.indicator (SchwartzMap.fourierTransformCLM ℂ f : EuclideanSpace ℝ (Fin d) → ℂ))

/-- **The ℓ²(Lᵖ) decoupling constant for a frequency neighborhood.** For `d ≥ 2`,
`0 < δ ≤ 1/2`, and `2 ≤ p ≤ ∞`, let `M = {(ξ, ‖ξ‖²) : ξ ∈ [-1/2, 1/2]^(d-1)}`
and take `Nδ(M)` to be its open Euclidean `δ`-neighborhood. Let `Θ` be a finite cover
of this neighborhood by measurable canonical caps above closed, axis-parallel cubes of
side `√δ`; a finite family has finite overlap. With Lebesgue measure, the usual closed
Fourier support, Mathlib's convention `𝓕 f(ξ) = ∫ exp(-2πi⟪x, ξ⟫) f(x) dx`, and
`fθ = 𝓕⁻(1θ · 𝓕 f)`, define
`Dₚ(Nδ(M), Θ) = inf {D > 0 : ∀ f ∈ S(ℝᵈ), supp(𝓕 f) ⊆ Nδ(M) →
  ‖f‖ₚ ≤ D (∑ θ ∈ Θ, ‖fθ‖ₚ²)^(1/2)}`.
The infimum and norms take values in `ℝ≥0∞`, with the infimum of an empty admissible
set equal to `∞`; the constants in the admissible set are positive real numbers.

Source: J. Bourgain and C. Demeter, *The proof of the l² decoupling conjecture*,
Ann. of Math. 182(1) (2015), 351–389, https://doi.org/10.4007/annals.2015.182.1.9;
this adapts the constant of its §1 (display (1)) and Remark 5.2, which is defined there
only for one cover `P_δ` of `Nδ(M)` by the regions
`{(ξ, η + ‖ξ‖²) : ξ ∈ C, |η| ≤ 2δ}` over cubes `C` of side `√δ` with lattice centres
in `[-1/2, 1/2]^(d-1)`. -/
public noncomputable def ell2DecouplingConstant (d : ℕ) (_hd : 2 ≤ d)
    (δ : ℝ) (_hδ : 0 < δ ∧ δ ≤ 1 / 2) (p : ℝ≥0∞) (_hp : 2 ≤ p)
    (Θ : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (_hcap : ∀ θ ∈ Θ, ∃ a : EuclideanSpace ℝ (Fin (d - 1)), θ = canonicalCap d δ a)
    (_hmeas : ∀ θ ∈ Θ, MeasurableSet θ)
    (_hcover : frequencyNeighborhood d δ ⊆ {x | ∃ θ ∈ Θ, x ∈ θ}) :
    {Dp : ℝ≥0∞ // Dp = sInf (ENNReal.ofReal ''
      {D : ℝ | 0 < D ∧ ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
        tsupport (SchwartzMap.fourierTransformCLM ℂ f : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
          frequencyNeighborhood d δ →
          eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) p volume ≤
            ENNReal.ofReal D *
              (∑ θ ∈ Θ, (eLpNorm (fourierPiece d θ f) p volume) ^ (2 : ℕ)) ^ (1 / 2 : ℝ)})} :=
  ⟨_, (have _ := _hd; have _ := _hδ; have _ := _hp; have _ := _hcap; have _ := _hmeas;
    have _ := _hcover; rfl)⟩

end MathlibExt.Analysis.Ell2DecouplingConstantWanted
