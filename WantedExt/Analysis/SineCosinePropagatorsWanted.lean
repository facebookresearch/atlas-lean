/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import MathlibExt.Geometry.Manifold.Riemannian.Laplacian

@[expose] public section

open MeasureTheory
open scoped FourierTransform

namespace MathlibExt.Analysis.SineCosinePropagatorsWanted

noncomputable abbrev WaveL2 (n : ℕ) :=
  Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))

theorem sineMultiplier_zero (t : ℝ) : t * Real.sinc (t * 0) = t := by
  simp

theorem sineMultiplier_of_ne_zero (t r : ℝ) (hr : r ≠ 0) :
    t * Real.sinc (t * r) = Real.sin (t * r) / r := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero ht hr)]
    field_simp

/-- **Sine and cosine propagators for the free wave equation.** For `n ≥ 1`, define
`S(t)` and `C(t)` as bounded complex-linear operators on `L²(ℝⁿ)` by the
almost-everywhere Fourier multiplier identities
`𝓕(S(t)h)(η) = t * sinc(t * r) * 𝓕(h)(η)` and
`𝓕(C(t)h)(η) = cos(t * r) * 𝓕(h)(η)`, where `r = 2π‖η‖`.
Here `𝓕` is Mathlib's cyclic-frequency `L²` Fourier transform, with phase
`exp(-2π i x · η)`; thus `ξ = 2π η` is angular frequency, with phase
`exp(-i x · ξ)`. The sine multiplier is `sin(t|ξ|)/|ξ|` for `ξ ≠ 0`
and is `t` at `ξ = 0`, as expressed by `sineMultiplier_of_ne_zero` and
`sineMultiplier_zero`.

Sources: B. K. Driver, *Analysis Tools with Applications*, Part 2,
Ch. 47, (47.1)–(47.4), p. 973,
https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=195;
J. K. Hunter, *Notes on Partial Differential Equations*, §5.B.1,
Definition 5.64, p. 168, and §5.B.4, Theorem 5.71, p. 171,
https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf#page=174. -/
def_wanted sineCosinePropagators (n : ℕ) (_hn : 1 ≤ n) :
    { SC : (ℝ → WaveL2 n →L[ℂ] WaveL2 n) × (ℝ → WaveL2 n →L[ℂ] WaveL2 n) //
      ∀ (t : ℝ) (h : WaveL2 n),
        (∀ᵐ η ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
          (𝓕 (SC.1 t h)) η =
            (↑(t * Real.sinc (t * (2 * Real.pi * ‖η‖))) : ℂ) * (𝓕 h) η) ∧
        (∀ᵐ η ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
          (𝓕 (SC.2 t h)) η =
            (↑(Real.cos (t * (2 * Real.pi * ‖η‖))) : ℂ) * (𝓕 h) η) }

end MathlibExt.Analysis.SineCosinePropagatorsWanted
