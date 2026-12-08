/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Basic

set_option autoImplicit false

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology MeasureTheory

namespace WantedExt.Probability.ConvolutionEquivalentDistributionsWanted

noncomputable def tail (μ : Measure ℝ) (u : ℝ) : ℝ :=
  1 - cdf μ u

def nonlattice (μ : Measure ℝ) : Prop :=
  ∀ b h : ℝ, 0 < h → μ (range (fun k : ℤ => b + h * k)) ≠ 1

def latticeSpanOne (μ : Measure ℝ) : Prop :=
  (∃ b : ℝ, μ (range (fun k : ℤ => b + (k : ℝ))) = 1) ∧
    ∀ b h : ℝ, 0 < h → μ (range (fun k : ℤ => b + h * k)) = 1 → h ≤ 1

def classL (α : ℝ) (μ : Measure ℝ) : Prop :=
  (∀ x : ℝ, 0 ≤ x → 0 < tail μ x) ∧
    ((nonlattice μ ∧ ∀ x : ℝ,
      Tendsto (fun u : ℝ => tail μ (u - x) / tail μ u)
        atTop (𝓝 (Real.exp (α * x)))) ∨
    (latticeSpanOne μ ∧
      Tendsto (fun n : ℕ => tail μ ((n : ℝ) - 1) / tail μ (n : ℝ))
        atTop (𝓝 (Real.exp α))))

noncomputable def delta (G : ProbabilityMeasure ℝ)
    (a : {a : ℝ // Integrable (fun u : ℝ => Real.exp (a * u))
      ((G : Measure ℝ).restrict (Ici 0))}) : ℝ :=
  mgf id ((G : Measure ℝ).restrict (Ici 0)) a.val

/-- **Convolution-equivalent distributions.** The classes `S(α)`, for `α ≥ 0`, consist of
probability laws supported on `[0, ∞)` whose tails are positive on `[0, ∞)`, satisfy the
`L(α)` tail-ratio condition, and have self-convolution tail ratio tending to `2M` for some
finite real `M`. Nonlattice means no translate `b + hℤ`, with `h > 0`, has full mass;
lattice of span one means a translate of `ℤ` has full mass and no translate of `hℤ`
with `h > 1` has full mass. The nonlattice shift and convolution limits use real arguments;
the lattice tail-ratio limit uses natural numbers, cast to reals before subtracting one.
The class `S(0)` is called the subexponential class. The notation `delta` is the integral
of `exp(a u)` over `[0, ∞)` and is defined on its integrable, hence finite, domain.

Source: C. Klüppelberg, A. E. Kyprianou and R. A. Maller,
"Ruin probabilities and overshoots for general Lévy insurance risk processes",
Annals of Applied Probability 14(4):1766–1801 (2004), Section 3, Definitions 3.1–3.3,
https://doi.org/10.1214/105051604000000927. -/
def_wanted convolutionEquivalentDistributions :
    {S : {α : ℝ // 0 ≤ α} → Set (ProbabilityMeasure ℝ) //
      ∀ (α : {α : ℝ // 0 ≤ α}) (G : ProbabilityMeasure ℝ),
        G ∈ S α ↔
          (G : Measure ℝ) (Ici 0) = 1 ∧
          classL α.val (G : Measure ℝ) ∧
          ∃ M : ℝ,
            Tendsto (fun u : ℝ =>
              tail ((G : Measure ℝ) ∗ (G : Measure ℝ)) u / tail (G : Measure ℝ) u)
              atTop (𝓝 (2 * M))}

end WantedExt.Probability.ConvolutionEquivalentDistributionsWanted
