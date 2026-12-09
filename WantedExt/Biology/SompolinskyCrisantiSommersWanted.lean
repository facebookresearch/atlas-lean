/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-! # Sompolinsky–Crisanti–Sommers random recurrent rate network -/

@[expose] public section

namespace WantedExt.Biology.SompolinskyCrisantiSommersWanted

open MeasureTheory ProbabilityTheory
open scoped ContDiff

def scsField {N : ℕ} (φ : ℝ → ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) : Fin N → ℝ :=
  fun i => -x i + ∑ j, J i j * φ (x j)

/-- **Sompolinsky–Crisanti–Sommers (SCS) random recurrent rate network.** Fix network size
`N ≥ 1`, coupling gain `g > 0`, and an odd, smooth, bounded, strictly increasing sigmoidal
transfer function `φ : ℝ → (-1, 1)` with `φ 0 = 0`, `deriv φ 0 = 1` and
`deriv φ x ∈ (0, 1]` for all `x` (canonically `φ = tanh`). The random synaptic coupling
matrix `J` has independent centered Gaussian entries `Jᵢⱼ ~ N(0, g²/N)`. The network is the
`N`-dimensional autonomous ODE system `dxᵢ/dt = -xᵢ + ∑ⱼ Jᵢⱼ φ(xⱼ)`: for each realization
`outcome`, `satisfies outcome x` holds exactly when the trajectory `x` has derivative
`scsField φ (J outcome) (x t)` at every `t ∈ ℝ`. The missing data is this solution predicate,
specified by the displayed equivalence, rather than a claim that solutions exist.
Measurability of the entries of `J` is a standard hypothesis supplied so that their law is
meaningful.

Sources: H. Sompolinsky, A. Crisanti and H. J. Sommers,
"Chaos in random neural networks", Physical Review Letters 61(3) (1988), 259–262, Eq. (1),
https://doi.org/10.1103/PhysRevLett.61.259; J. Kadmon and H. Sompolinsky,
"Transition to chaos in random neuronal networks", Physical Review X 5(4) (2015), 041030,
https://doi.org/10.1103/PhysRevX.5.041030. -/
public def_wanted sompolinskyCrisantiSommersRateNetwork
    (N : ℕ) (hN : 1 ≤ N)
    (g : ℝ) (hg : 0 < g)
    (φ : ℝ → ℝ)
    (hφ_odd : Function.Odd φ)
    (hφ_smooth : ContDiff ℝ ∞ φ)
    (hφ_range : ∀ x, φ x ∈ Set.Ioo (-1) 1)
    (hφ_mono : StrictMono φ)
    (hφ_zero : φ 0 = 0)
    (hφ_slope : deriv φ 0 = 1)
    (hφ_deriv : ∀ x, deriv φ x ∈ Set.Ioc 0 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (J : Ω → Matrix (Fin N) (Fin N) ℝ)
    (hJ_meas : ∀ i j, Measurable (fun outcome => J outcome i j))
    (hJ_indep : iIndepFun (fun (ij : Fin N × Fin N) (outcome : Ω) => J outcome ij.1 ij.2) P)
    (hJ_law : ∀ i j, Measure.map (fun outcome => J outcome i j) P =
      gaussianReal 0 ⟨g ^ 2 / (N : ℝ), div_nonneg (sq_nonneg g) (Nat.cast_nonneg N)⟩) :
    { satisfies : Ω → (ℝ → Fin N → ℝ) → Prop //
      ∀ outcome x, satisfies outcome x ↔
        ∀ t, HasDerivAt x (scsField φ (J outcome) (x t)) t }

end WantedExt.Biology.SompolinskyCrisantiSommersWanted
