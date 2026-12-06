/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Regular graphons minimize the reproduction number at fixed mean degree

Consider the kernel SIS model on a probability space `(Ω, ℱ, μ)` with transmission
kernel in graphon form `κ(x, dy) = β W(x, y) θ μ(dy)`, where `W : Ω × Ω → [0, 1]`
is a symmetric measurable graphon and the susceptibility `β > 0`, infectiousness
`θ > 0` and recovery rate `γ > 0` are constants. Write
`deg_W(x) = ∫_Ω W(x, y) μ(dy)` (`graphonDegree`) and `d_W = ∫_Ω deg_W dμ`
(`meanDegree`), and `R₀[W] = r(T_{k/γ})` with `k = β W θ`.

Corollary (Delmas, Dronnier and Zitt, Corollary 1.8): fix `p ∈ [0, 1]`. Among all
graphons `W` with mean degree `d_W ≥ p`, the smallest value of `R₀[W]` is attained
by graphons of constant degree `deg_W ≡ p`, for which `R₀[W] = β θ p / γ`. So, at
a given average contact intensity, degree heterogeneity can only raise the
reproduction number; the homogeneous (regular) contact structure is the least
favourable to an outbreak. The bounds are Lemma 6.2 (degree bounds on `R₀`) via
the Collatz–Wielandt inequality (Proposition 3.3).

`R₀` is formalized as Mathlib's Gelfand radius `gelfandRadius K` (the spectral
radius) of the next-generation operator `K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ` with
`(K φ)(x) = (β θ / γ) ∫_Ω W(x, y) φ(y) μ(dy)` (`hK`), the `L²` form natural for
symmetric kernels; the source's `R₀` is independent of the `Lᵖ` space. `IsGraphon`
is joint measurability, symmetry and range in `[0, 1]`, generalizing the
real-plane `IsGraphon` to a general probability space. Regularity is
`∀ x, graphonDegree μ W x = p` (everywhere, as `≡` states); the constant graphon
`W ≡ p` witnesses that the bound is attained, with mean `p`.

Sources: Jean-François Delmas, Dylan Dronnier and Pierre-André Zitt, "An
Infinite-Dimensional SIS Model", arXiv (2020), Corollary 1.8, Lemma 6.2
(degree bounds on `R₀`) and Proposition 3.3 (Collatz–Wielandt inequality),
https://doi.org/10.48550/arXiv.2006.08241. Published version: Journal of
Differential Equations 313 (2022), 1–53,
https://doi.org/10.1016/j.jde.2021.12.024; locators above refer to the arXiv
version.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

namespace WantedExt.Biology.Epidemiology.RegularGraphonMinimizesReproductionWanted

open MeasureTheory

/-- **Graphon on a general space.** A graphon is a function `W : Ω → Ω → ℝ` that
is jointly measurable (measurable as a function on `Ω × Ω`), symmetric
(`W x y = W y x` for all `x, y`) and takes values in `[0, 1]` everywhere. This
generalizes the real-plane graphon to the probability space of the kernel SIS
model. -/
def IsGraphon {Ω : Type*} [MeasurableSpace Ω] (W : Ω → Ω → ℝ) : Prop :=
  Measurable (Function.uncurry W) ∧ (∀ x y, W x y = W y x) ∧
    ∀ x y, W x y ∈ Set.Icc (0 : ℝ) 1

/-- **Graphon degree.** For a measure `μ` on a measurable space `Ω` and a function `W : Ω → Ω → ℝ`,
`deg_W(x) = ∫_Ω W(x, y) μ(dy)`, the mean contact intensity from `x`, with the integral read as `0`
when `y ↦ W(x, y)` is not `μ`-integrable. Delmas, Dronnier and Zitt (2020, eq. (6)) define `deg_W`
for a graphon `W` on a probability space `(Ω, ℱ, μ)`, where the two values agree. -/
noncomputable def graphonDegree {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → Ω → ℝ) (x : Ω) : ℝ :=
  ∫ y, W x y ∂μ

/-- **Mean degree.** For a measure `μ` on a measurable space `Ω` and a function `W : Ω → Ω → ℝ`,
`d_W = ∫_Ω deg_W dμ`, the average contact intensity, where `deg_W` is the graphon degree
(`graphonDegree`) and the integral is read as `0` when `deg_W` is not `μ`-integrable. Delmas,
Dronnier and Zitt (2020, eq. (6)) define `d_W` for a graphon `W` on a probability space `(Ω, ℱ, μ)`,
where the two values agree. -/
noncomputable def meanDegree {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → Ω → ℝ) : ℝ :=
  ∫ x, graphonDegree μ W x ∂μ

/-- **Regular graphons minimize `R₀` at fixed mean degree** (Delmas, Dronnier and Zitt, Corollary
1.8 via Lemma 6.2 and Proposition 3.3). Fix `p ∈ [0, 1]` and constants `β, θ, γ > 0`. For a graphon
`W` on a probability space with next-generation operator `K` of kernel `β θ W / γ`, if the mean
degree satisfies `d_W ≥ p` then `R₀ = gelfandRadius K ≥ β θ p / γ`; if moreover `deg_W ≡ p`
(constant degree `p` everywhere) then `R₀ = β θ p / γ`. Hence the homogeneous (regular) contact
structure attains the smallest reproduction number among graphons of mean degree at least `p`; the
constant graphon `W ≡ p` is such a minimizer, since it is a graphon with `deg_W ≡ p`.

Sources: Delmas, Dronnier and Zitt (2020), Corollary 1.8; Lemma 6.2 (degree
bounds on `R₀`), Remark 6.4 (the value at constant degree), Proposition 3.3 (Collatz–Wielandt
inequality). -/
theorem_wanted minimizes_R0_of_constantDegree {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (W : Ω → Ω → ℝ) (β θ γ p : ℝ) (hβ : 0 < β) (hθ : 0 < θ) (hγ : 0 < γ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hW : IsGraphon W)
    (K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hK : ∀ φ : Lp ℝ 2 μ,
      ((K φ : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun x => (β * θ / γ) * ∫ y, W x y * φ y ∂μ) :
    (meanDegree μ W ≥ p → β * θ * p / γ ≤ gelfandRadius K) ∧
    ((∀ x, graphonDegree μ W x = p) → gelfandRadius K = β * θ * p / γ)

end WantedExt.Biology.Epidemiology.RegularGraphonMinimizesReproductionWanted
