/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Projection of a density onto a parametric model by a two-argument discrepancy

Fix a reference measure `μ` on the outcome space `ℝ` (the source integrates over the support of
the outcome: the real line with Lebesgue measure, or `[0, 1]`), a target density `p : ℝ → ℝ`, a
parametric model `g β : ℝ → ℝ` with parameter `β : Fin k → ℝ`, a set `Θ` of admissible
parameters, and a discrepancy function `f : ℝ → ℝ → ℝ` of two arguments. The distance is
`discrepancyDistance μ f p q = ∫ f (p y) (q y) * q y ∂μ` and the projection is a minimizer of
`β ↦ discrepancyDistance μ f p (g β)` over `Θ` (`projectionSet`, `projectionParameter`).

`Θ` is explicit because the formula for the distance is the source's only for parameters for which
it is defined: with Lean's conventions `x / 0 = 0` and Bochner integrals of non-integrable functions
being `0`, a member that vanishes on a set of positive `μ`-measure, or whose integrand is not
integrable, gets a Lean value that is not the source's distance (for the Kullback–Leibler
discrepancy the source has `+∞` where the target is positive; for the squared `L²` discrepancy it
has the finite value `‖p - g‖²`). `Θ` should consist of parameters without that defect, that is, be
a subset of `admissibleParameters`. When the model is a family of densities and the target is a
density, as for the exponential family of Example 1a, `Θ` should also consist of parameters whose
member is a probability density (`densityParameters`): a member that is not normalized can have
a negative Kullback–Leibler value below every genuine one and then rule every genuine minimizer
out of `projectionSet`. With Lebesgue measure on `ℝ`, `β = 0` of an exponential family is such a
member, so it must be left out of `Θ`.

This file proves that a minimizer in the interior of `Θ` solves the moment condition
`projectionMoment μ f f₂' p g β = 0` (`projectionMoment_eq_zero`), where
`projectionMoment μ f f₂' p g β j =
∫ ∂g(y; β)/∂β_j * (f (p y) (g β y) + g β y * f₂' (p y) (g β y)) ∂μ`.
It works out the integrand of the moment (`momentBracket`) for the squared `L²` distance and the
Kullback–Leibler divergence, and the moment equations for a truncated series model with the
squared `L²` distance (`truncatedSeries_orthogonality`) and for an exponential family with the
Kullback–Leibler divergence (`expFamily_moment_matching`).

Nothing here uses probability: `p` is any function. The hypotheses "`g` is differentiable in
`β`" and "`f` is differentiable in its second argument with derivative `f₂'`" are explicit
arguments (`hg`, `hf`) on a neighbourhood `s` of the minimizer; the step "differentiation under
the integral sign is justified" is the explicit hypothesis `MomentRegularity`, the standard
dominated-convergence conditions of Mathlib's `hasFDerivAt_integral_of_dominated_of_fderiv_le`.

Source: E. H. Kennedy, S. Balakrishnan and L. Wasserman, "Semiparametric counterfactual density
estimation", Biometrika (2023), https://doi.org/10.1093/biomet/asad017, Section 3.1 (eqs. (6)–(8),
Examples 1a, 1b, 2a, 2b, Proposition 1, Corollaries 1–3). The explicit regularity hypotheses, the
parameter set `Θ`, the reference measure and the pointwise form of the Kullback–Leibler bracket
are derived or chosen here.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.DensityProjection

open MeasureTheory Filter Topology

/-- The distance `D_f(p, q) = ∫ f(p(y), q(y)) q(y) dμ(y)` of eq. (7) of the source, for a
discrepancy function `f : ℝ → ℝ → ℝ` with two arguments and a reference measure `μ`. The integral
is the Bochner integral, so a non-integrable integrand has the default value `0`; see the module
documentation and `admissibleParameters`. -/
noncomputable def discrepancyDistance (μ : Measure ℝ) (f : ℝ → ℝ → ℝ) (p q : ℝ → ℝ) : ℝ :=
  ∫ y, f (p y) (q y) * q y ∂μ

/-- The parameters `β` of the model `g β` for which the distance `∫ f(p, g β) g β dμ` is given by
its formula: the integrand is `μ`-integrable and `g β` is nonzero `μ`-almost everywhere. For a
member outside this set the Lean value can differ from the source's distance (`x / 0 = 0`,
`∫ (non-integrable) = 0`). It does not say that the member is a probability density: see
`densityParameters`. -/
def admissibleParameters {k : ℕ} (μ : Measure ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ → ℝ)
    (g : (Fin k → ℝ) → ℝ → ℝ) : Set (Fin k → ℝ) :=
  {β | Integrable (fun y => f (p y) (g β y) * g β y) μ ∧ ∀ᵐ y ∂μ, g β y ≠ 0}

/-- The parameters `β` for which the member `g β` is a probability density for `μ`: nonnegative
almost everywhere, integrable, with integral one. -/
def densityParameters {k : ℕ} (μ : Measure ℝ) (g : (Fin k → ℝ) → ℝ → ℝ) :
    Set (Fin k → ℝ) :=
  {β | (∀ᵐ y ∂μ, 0 ≤ g β y) ∧ Integrable (g β) μ ∧ ∫ y, g β y ∂μ = 1}

/-- The minimizers `β₀ ∈ Θ` of `β ↦ discrepancyDistance μ f p (g β)` over the set `Θ` of parameters
(see the module documentation for how to choose `Θ`): eq. (6) of the source, `β₀ = arg min_β
D_f(p, g(·; β))`, for the model `{g β : β ∈ Θ}` (`g β y` is `g(y; β)`). It may be empty, or have
several points. The source takes `Θ = ℝᵏ` and a minimizer in its interior; here the interior
condition is `Θ ∈ 𝓝 β₀`. -/
def projectionSet {k : ℕ} (μ : Measure ℝ) (Θ : Set (Fin k → ℝ)) (f : ℝ → ℝ → ℝ)
    (p : ℝ → ℝ) (g : (Fin k → ℝ) → ℝ → ℝ) : Set (Fin k → ℝ) :=
  {β₀ | β₀ ∈ Θ ∧ ∀ β ∈ Θ, discrepancyDistance μ f p (g β₀) ≤ discrepancyDistance μ f p (g β)}

/-- The projection parameter `β₀ = arg min_β D_f(p, g(·; β))` of eq. (6): the unique minimizer
over `Θ` when `projectionSet μ Θ f p g` has exactly one element, and `0` otherwise (a junk value;
see `projectionParameter_mem` and `eq_projectionParameter` for the case that matters). -/
noncomputable def projectionParameter {k : ℕ} (μ : Measure ℝ) (Θ : Set (Fin k → ℝ))
    (f : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (g : (Fin k → ℝ) → ℝ → ℝ) : Fin k → ℝ :=
  open Classical in
  if h : ∃! β, β ∈ projectionSet μ Θ f p g then h.exists.choose else 0

/-- When the minimizer is unique, the projection parameter is a minimizer. -/
theorem projectionParameter_mem {k : ℕ} {μ : Measure ℝ} {Θ : Set (Fin k → ℝ)}
    {f : ℝ → ℝ → ℝ} {p : ℝ → ℝ} {g : (Fin k → ℝ) → ℝ → ℝ}
    (h : ∃! β, β ∈ projectionSet μ Θ f p g) :
    projectionParameter μ Θ f p g ∈ projectionSet μ Θ f p g := by
  unfold projectionParameter
  split_ifs
  exact h.exists.choose_spec

/-- When the minimizer is unique, it is the projection parameter. -/
theorem eq_projectionParameter {k : ℕ} {μ : Measure ℝ} {Θ : Set (Fin k → ℝ)}
    {f : ℝ → ℝ → ℝ} {p : ℝ → ℝ} {g : (Fin k → ℝ) → ℝ → ℝ} {β₀ : Fin k → ℝ}
    (h : ∃! β, β ∈ projectionSet μ Θ f p g) (hβ₀ : β₀ ∈ projectionSet μ Θ f p g) :
    β₀ = projectionParameter μ Θ f p g :=
  h.unique hβ₀ (projectionParameter_mem h)

/-- The `j`-th partial derivative `∂g(y; β)/∂β_j` of the model at `β`, as the Fréchet
derivative of `β ↦ g β y` applied to the `j`-th basis vector. It is the default value `0` when
`g · y` is not differentiable at `β`. -/
noncomputable def modelGradient {k : ℕ} (g : (Fin k → ℝ) → ℝ → ℝ) (β : Fin k → ℝ)
    (j : Fin k) (y : ℝ) : ℝ :=
  fderiv ℝ (fun β' => g β' y) β (Pi.single j 1)

/-- The bracket `f(p(y), g(y; β)) + g(y; β) f₂'(p(y), g(y; β))` of the moment (8) of the source,
where `f₂'` stands for the derivative of `f` in its second argument. -/
noncomputable def momentBracket (f f₂' : ℝ → ℝ → ℝ) (p : ℝ → ℝ) {k : ℕ}
    (g : (Fin k → ℝ) → ℝ → ℝ) (β : Fin k → ℝ) (y : ℝ) : ℝ :=
  f (p y) (g β y) + g β y * f₂' (p y) (g β y)

/-- The `j`-th coordinate of the moment `m(β)` of eq. (8) of the source:
`∫ ∂g(y; β)/∂β_j * {f(p(y), g(y; β)) + g(y; β) f₂'(p(y), g(y; β))} dμ(y)` (a Bochner integral,
`0` if the integrand is not integrable). -/
noncomputable def projectionMoment {k : ℕ} (μ : Measure ℝ) (f f₂' : ℝ → ℝ → ℝ) (p : ℝ → ℝ)
    (g : (Fin k → ℝ) → ℝ → ℝ) (β : Fin k → ℝ) (j : Fin k) : ℝ :=
  ∫ y, modelGradient g β j y * momentBracket f f₂' p g β y ∂μ

/-- The domination conditions that justify differentiating
`β ↦ discrepancyDistance μ f p (g β)` under the integral sign at `β₀`, on the neighbourhood `s`
of `β₀`: the integrand `y ↦ f(p y, g β y) g β y` is integrable for `β` near `β₀`, the claimed
derivative of the integrand, `momentBracket • fderiv (g · y)`, is a.e.-measurable at `β₀` and,
for `β ∈ s`, bounded in norm by a `μ`-integrable function of `y` not depending on `β`. They imply
the hypotheses of Mathlib's `hasFDerivAt_integral_of_dominated_of_fderiv_le`, which is how
differentiation under the integral sign is proved. -/
structure MomentRegularity {k : ℕ} (μ : Measure ℝ) (f f₂' : ℝ → ℝ → ℝ) (p : ℝ → ℝ)
    (g : (Fin k → ℝ) → ℝ → ℝ) (s : Set (Fin k → ℝ)) (β₀ : Fin k → ℝ) : Prop where
  /-- an integrable bound on the derivative of the integrand, uniform for `β ∈ s` -/
  dominated : ∃ bound : ℝ → ℝ, Integrable bound μ ∧
    ∀ᵐ y ∂μ, ∀ β ∈ s, ‖momentBracket f f₂' p g β y • fderiv ℝ (fun β' => g β' y) β‖ ≤ bound y
  /-- integrability of the integrand for `β` near `β₀` -/
  integrable_nhds : ∀ᶠ β in 𝓝 β₀, Integrable (fun y => f (p y) (g β y) * g β y) μ
  /-- measurability of the derivative of the integrand at `β₀` -/
  aestronglyMeasurable_deriv : AEStronglyMeasurable
    (fun y => momentBracket f f₂' p g β₀ y • fderiv ℝ (fun β' => g β' y) β₀) μ

/-- Chain rule under the integral sign: under the domination conditions `MomentRegularity`,
`g · y` differentiable in `β` and `f (p y)` having derivative `f₂' (p y) (g β y)` at `g β y`
(for `μ`-almost every `y` and every `β ∈ s`), the derivative of `β ↦ D_f(p, g(·; β))` at `β₀` is
`∫ momentBracket • fderiv (g · y) β₀ dμ`. -/
theorem hasFDerivAt_discrepancyDistance {k : ℕ} {μ : Measure ℝ} {f f₂' : ℝ → ℝ → ℝ}
    {p : ℝ → ℝ} {g : (Fin k → ℝ) → ℝ → ℝ} {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ}
    (hs : s ∈ 𝓝 β₀)
    (hg : ∀ᵐ y ∂μ, ∀ β ∈ s, DifferentiableAt ℝ (fun β' => g β' y) β)
    (hf : ∀ᵐ y ∂μ, ∀ β ∈ s, HasDerivAt (f (p y)) (f₂' (p y) (g β y)) (g β y))
    (h : MomentRegularity μ f f₂' p g s β₀) :
    HasFDerivAt (fun β => discrepancyDistance μ f p (g β))
      (∫ y, momentBracket f f₂' p g β₀ y • fderiv ℝ (fun β' => g β' y) β₀ ∂μ) β₀ := by
  obtain ⟨bound, hbi, hb⟩ := h.dominated
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun β y => f (p y) (g β y) * g β y)
    (F' := fun β y => momentBracket f f₂' p g β y • fderiv ℝ (fun β' => g β' y) β)
    (bound := bound) hs (h.integrable_nhds.mono fun _ hβ => hβ.aestronglyMeasurable)
    h.integrable_nhds.self_of_nhds h.aestronglyMeasurable_deriv hb hbi ?_
  filter_upwards [hg, hf] with y hy1 hy2 β hβ
  have h1 := (hy2 β hβ).comp_hasFDerivAt β (hy1 β hβ).hasFDerivAt
  have h2 := h1.mul (hy1 β hβ).hasFDerivAt
  refine HasFDerivAt.congr_fderiv (f := fun β' => f (p y) (g β' y) * g β' y) h2 ?_
  simp only [momentBracket, Function.comp_apply, add_smul, smul_smul]

/-- **Proposition 1** of the source, from a local minimizer: if `β₀` is a local minimizer of
`β ↦ D_f(p, g(·; β))` (the only property of a minimizer that the proof uses), `g` is differentiable
in `β` and `f` is differentiable in its second argument with derivative `f₂'` (`hg`, `hf`, near
`β₀`) and differentiation under the integral sign is justified (`MomentRegularity`), then `β₀`
solves the moment condition `m(β₀) = 0` of eq. (8): `projectionMoment μ f f₂' p g β₀ j = 0` for
every coordinate `j`. -/
theorem projectionMoment_eq_zero_of_isLocalMin {k : ℕ} {μ : Measure ℝ} {f f₂' : ℝ → ℝ → ℝ}
    {p : ℝ → ℝ} {g : (Fin k → ℝ) → ℝ → ℝ} {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ}
    (hs : s ∈ 𝓝 β₀)
    (hg : ∀ᵐ y ∂μ, ∀ β ∈ s, DifferentiableAt ℝ (fun β' => g β' y) β)
    (hf : ∀ᵐ y ∂μ, ∀ β ∈ s, HasDerivAt (f (p y)) (f₂' (p y) (g β y)) (g β y))
    (h : MomentRegularity μ f f₂' p g s β₀)
    (hmin : IsLocalMin (fun β => discrepancyDistance μ f p (g β)) β₀) (j : Fin k) :
    projectionMoment μ f f₂' p g β₀ j = 0 := by
  have hD := hasFDerivAt_discrepancyDistance hs hg hf h
  have h0 := hmin.hasFDerivAt_eq_zero hD
  have hint : Integrable
      (fun y => momentBracket f f₂' p g β₀ y • fderiv ℝ (fun β' => g β' y) β₀) μ := by
    obtain ⟨bound, hbi, hb⟩ := h.dominated
    refine Integrable.mono' hbi h.aestronglyMeasurable_deriv ?_
    filter_upwards [hb] with y hy using hy β₀ (mem_of_mem_nhds hs)
  have := congrArg (fun L => L (Pi.single j 1)) h0
  simp only [zero_apply] at this
  rw [ContinuousLinearMap.integral_apply hint] at this
  unfold projectionMoment modelGradient
  rw [← this]
  congr 1; ext y
  simp [mul_comm]

/-- **Proposition 1** of the source: a minimizer `β₀` of `β ↦ D_f(p, g(·; β))` over the set `Θ`
of admissible parameters, in the interior of `Θ` (`Θ ∈ 𝓝 β₀`; for `Θ = ℝᵏ` this is the source's
"interior" condition), solves the moment condition `m(β₀) = 0` of eq. (8). Hypotheses as in
`projectionMoment_eq_zero_of_isLocalMin`. Uniqueness of the minimizer is not needed (it makes `β₀`
the projection parameter, `projectionMoment_projectionParameter`). -/
theorem projectionMoment_eq_zero {k : ℕ} {μ : Measure ℝ} {Θ : Set (Fin k → ℝ)}
    {f f₂' : ℝ → ℝ → ℝ} {p : ℝ → ℝ} {g : (Fin k → ℝ) → ℝ → ℝ} {s : Set (Fin k → ℝ)}
    {β₀ : Fin k → ℝ} (hΘ : Θ ∈ 𝓝 β₀) (hs : s ∈ 𝓝 β₀)
    (hg : ∀ᵐ y ∂μ, ∀ β ∈ s, DifferentiableAt ℝ (fun β' => g β' y) β)
    (hf : ∀ᵐ y ∂μ, ∀ β ∈ s, HasDerivAt (f (p y)) (f₂' (p y) (g β y)) (g β y))
    (h : MomentRegularity μ f f₂' p g s β₀) (hβ₀ : β₀ ∈ projectionSet μ Θ f p g) (j : Fin k) :
    projectionMoment μ f f₂' p g β₀ j = 0 :=
  projectionMoment_eq_zero_of_isLocalMin hs hg hf h
    (Filter.mem_of_superset hΘ fun β hβ => hβ₀.2 β hβ) j

/-- Proposition 1 for the projection parameter itself: when the minimizer of eq. (6) over `Θ` is
unique and lies in the interior of `Θ`, the projection parameter solves the moment condition. Same
hypotheses as `projectionMoment_eq_zero`, with the source's uniqueness assumption. -/
theorem projectionMoment_projectionParameter {k : ℕ} {μ : Measure ℝ} {Θ : Set (Fin k → ℝ)}
    {f f₂' : ℝ → ℝ → ℝ} {p : ℝ → ℝ} {g : (Fin k → ℝ) → ℝ → ℝ} {s : Set (Fin k → ℝ)}
    (hu : ∃! β, β ∈ projectionSet μ Θ f p g) (hΘ : Θ ∈ 𝓝 (projectionParameter μ Θ f p g))
    (hs : s ∈ 𝓝 (projectionParameter μ Θ f p g))
    (hg : ∀ᵐ y ∂μ, ∀ β ∈ s, DifferentiableAt ℝ (fun β' => g β' y) β)
    (hf : ∀ᵐ y ∂μ, ∀ β ∈ s, HasDerivAt (f (p y)) (f₂' (p y) (g β y)) (g β y))
    (h : MomentRegularity μ f f₂' p g s (projectionParameter μ Θ f p g)) (j : Fin k) :
    projectionMoment μ f f₂' p g (projectionParameter μ Θ f p g) j = 0 :=
  projectionMoment_eq_zero hΘ hs hg hf h (projectionParameter_mem hu) j

/-! ### The squared `L²` distance and the Kullback–Leibler divergence -/

/-- The discrepancy function `f(p, q) = (p - q)² / q` of Example 2a of the source, for which
`D_f(p, q) = ‖p - q‖₂²` when `q ≠ 0` (`discrepancyDistance_squaredL2`). Division by zero is `0`. -/
noncomputable def squaredL2Discrepancy (p q : ℝ) : ℝ := (p - q) ^ 2 / q

/-- The derivative `∂f/∂q = {-2 (p - q) q - (p - q)²} / q²` of `squaredL2Discrepancy p` in its
second argument (`hasDerivAt_squaredL2Discrepancy`). -/
noncomputable def squaredL2Deriv (p q : ℝ) : ℝ := (-2 * (p - q) * q - (p - q) ^ 2) / q ^ 2

/-- For `q ≠ 0`, `q ↦ (p - q)² / q` has derivative `squaredL2Deriv p q`. -/
theorem hasDerivAt_squaredL2Discrepancy {p q : ℝ} (hq : q ≠ 0) :
    HasDerivAt (squaredL2Discrepancy p) (squaredL2Deriv p q) q := by
  have h1 : HasDerivAt (fun q : ℝ => (p - q) ^ 2) (-2 * (p - q)) q := by
    have := ((hasDerivAt_id q).const_sub p).fun_pow 2
    simpa using this
  have h2 : HasDerivAt (fun q : ℝ => (p - q) ^ 2 / q) _ q := h1.div (hasDerivAt_id q) hq
  refine h2.congr_deriv ?_
  simp only [squaredL2Deriv]
  ring

/-- **Corollary 1**, squared `L²` case, pointwise: for `q ≠ 0`,
`f(p, q) + q f₂'(p, q) = 2 (q - p)`. -/
theorem squaredL2_bracket {p q : ℝ} (hq : q ≠ 0) :
    squaredL2Discrepancy p q + q * squaredL2Deriv p q = 2 * (q - p) := by
  unfold squaredL2Discrepancy squaredL2Deriv
  field_simp
  ring

/-- Example 2a: for `q` nonzero `μ`-almost everywhere, the distance of `squaredL2Discrepancy` is
the squared `L²(μ)` distance `∫ (p - q)² dμ`. -/
theorem discrepancyDistance_squaredL2 (μ : Measure ℝ) (p q : ℝ → ℝ) (hq : ∀ᵐ y ∂μ, q y ≠ 0) :
    discrepancyDistance μ squaredL2Discrepancy p q = ∫ y, (p y - q y) ^ 2 ∂μ := by
  unfold discrepancyDistance
  refine integral_congr_ae ?_
  filter_upwards [hq] with y hy
  unfold squaredL2Discrepancy
  field_simp

/-- The discrepancy function `f(p, q) = (p / q) log (p / q)` of Example 2b of the source
(Kullback–Leibler). With Lean's conventions `log 0 = 0` and `x / 0 = 0`, `f(0, q) = 0` and
`f(p, 0) = 0`. -/
noncomputable def klDiscrepancy (p q : ℝ) : ℝ := p / q * Real.log (p / q)

/-- The derivative `∂f/∂q = -(p / q²) (log (p / q) + 1)` of `klDiscrepancy p` in its second
argument (`hasDerivAt_klDiscrepancy`). -/
noncomputable def klDeriv (p q : ℝ) : ℝ := -(p / q ^ 2) * (Real.log (p / q) + 1)

/-- For `q ≠ 0` (and every real `p`, including `0` and negative values), `q ↦ (p / q) log (p / q)`
has derivative `klDeriv p q`. -/
theorem hasDerivAt_klDiscrepancy {p q : ℝ} (hq : q ≠ 0) :
    HasDerivAt (klDiscrepancy p) (klDeriv p q) q := by
  by_cases hp : p = 0
  · subst hp
    have : klDiscrepancy 0 = fun _ => 0 := by ext q; simp [klDiscrepancy]
    rw [this]
    simpa [klDeriv] using hasDerivAt_const q (0 : ℝ)
  · have h1 : HasDerivAt (fun q : ℝ => p / q) (-(p / q ^ 2)) q := by
      have := (hasDerivAt_inv hq).const_mul p
      convert this using 1
      · ext x; simp [div_eq_mul_inv]
      · field_simp
    have h2 : HasDerivAt (fun q : ℝ => Real.log (p / q)) (-(p / q ^ 2) / (p / q)) q :=
      h1.log (div_ne_zero hp hq)
    have h3 : HasDerivAt (fun q : ℝ => p / q * Real.log (p / q)) _ q := h1.mul h2
    refine h3.congr_deriv ?_
    simp only [klDeriv]
    field_simp
    ring

/-- **Corollary 1**, Kullback–Leibler case, pointwise: for `q ≠ 0`,
`f(p, q) + q f₂'(p, q) = -p / q`. The source prints `1 - p / q`; the two differ by the constant
`1`, which does not change the integrated moment when every `g(·; β)` integrates to one
(`integral_modelGradient_mul_add_const`), but the bracket itself is `-p / q`. -/
theorem kl_bracket {p q : ℝ} (hq : q ≠ 0) :
    klDiscrepancy p q + q * klDeriv p q = -(p / q) := by
  unfold klDiscrepancy klDeriv
  field_simp
  ring

/-- Example 2b: for `q` nonzero `μ`-almost everywhere, the distance of `klDiscrepancy` is
`∫ log (p / q) * p dμ`, the Kullback–Leibler divergence. -/
theorem discrepancyDistance_kl (μ : Measure ℝ) (p q : ℝ → ℝ) (hq : ∀ᵐ y ∂μ, q y ≠ 0) :
    discrepancyDistance μ klDiscrepancy p q = ∫ y, Real.log (p y / q y) * p y ∂μ := by
  unfold discrepancyDistance
  refine integral_congr_ae ?_
  filter_upwards [hq] with y hy
  unfold klDiscrepancy
  field_simp

/-- **Corollary 1** (squared `L²`) at a point `β`, `y` where `g β y ≠ 0`: the bracket of the
moment is `2 (g β y - p y)`. -/
theorem momentBracket_squaredL2 {k : ℕ} (p : ℝ → ℝ) (g : (Fin k → ℝ) → ℝ → ℝ)
    (β : Fin k → ℝ) (y : ℝ) (h : g β y ≠ 0) :
    momentBracket squaredL2Discrepancy squaredL2Deriv p g β y = 2 * (g β y - p y) :=
  squaredL2_bracket h

/-- **Corollary 1** (Kullback–Leibler) at a point where `g β y ≠ 0`: the bracket of the moment is
`-(p y / g β y)`. -/
theorem momentBracket_kl {k : ℕ} (p : ℝ → ℝ) (g : (Fin k → ℝ) → ℝ → ℝ)
    (β : Fin k → ℝ) (y : ℝ) (h : g β y ≠ 0) :
    momentBracket klDiscrepancy klDeriv p g β y = -(p y / g β y) :=
  kl_bracket h

/-- **Corollary 1**, squared `L²`: for `g β` nonzero `μ`-almost everywhere,
`m_j(β) = ∫ ∂g/∂β_j * 2 {g - p} dμ`. -/
theorem projectionMoment_squaredL2 {k : ℕ} (μ : Measure ℝ) (p : ℝ → ℝ)
    (g : (Fin k → ℝ) → ℝ → ℝ) (β : Fin k → ℝ) (h : ∀ᵐ y ∂μ, g β y ≠ 0) (j : Fin k) :
    projectionMoment μ squaredL2Discrepancy squaredL2Deriv p g β j =
      ∫ y, modelGradient g β j y * (2 * (g β y - p y)) ∂μ := by
  unfold projectionMoment
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [momentBracket_squaredL2 p g β y hy]

/-- **Corollary 1**, Kullback–Leibler: for `g β` nonzero `μ`-almost everywhere,
`m_j(β) = ∫ ∂g/∂β_j * (-(p / g)) dμ`. -/
theorem projectionMoment_kl {k : ℕ} (μ : Measure ℝ) (p : ℝ → ℝ) (g : (Fin k → ℝ) → ℝ → ℝ)
    (β : Fin k → ℝ) (h : ∀ᵐ y ∂μ, g β y ≠ 0) (j : Fin k) :
    projectionMoment μ klDiscrepancy klDeriv p g β j =
      ∫ y, modelGradient g β j y * (-(p y / g β y)) ∂μ := by
  unfold projectionMoment
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [momentBracket_kl p g β y hy]

/-! ### Constants in the bracket drop out when the model integrates to one -/

/-- The domination conditions that justify differentiating `β ↦ ∫ g β dμ` under the integral
sign at `β₀` on the neighbourhood `s`: `g · y` is differentiable on `s` for `μ`-almost every `y`
with derivative bounded by a `μ`-integrable function, `g β` is a.e.-measurable for `β` near `β₀`
and integrable at `β₀`, and `y ↦ fderiv (g · y) β₀` is a.e.-measurable. -/
structure NormalizationRegularity {k : ℕ} (μ : Measure ℝ) (g : (Fin k → ℝ) → ℝ → ℝ)
    (s : Set (Fin k → ℝ)) (β₀ : Fin k → ℝ) : Prop where
  /-- differentiability in `β` -/
  differentiable : ∀ᵐ y ∂μ, ∀ β ∈ s, DifferentiableAt ℝ (fun β' => g β' y) β
  /-- an integrable bound on the derivative, uniform for `β ∈ s` -/
  dominated : ∃ bound : ℝ → ℝ, Integrable bound μ ∧
    ∀ᵐ y ∂μ, ∀ β ∈ s, ‖fderiv ℝ (fun β' => g β' y) β‖ ≤ bound y
  /-- measurability of `g β` for `β` near `β₀` -/
  aestronglyMeasurable_nhds : ∀ᶠ β in 𝓝 β₀, AEStronglyMeasurable (g β) μ
  /-- integrability of `g β₀` -/
  integrable : Integrable (g β₀) μ
  /-- measurability of the derivative at `β₀` -/
  aestronglyMeasurable_deriv :
    AEStronglyMeasurable (fun y => fderiv ℝ (fun β' => g β' y) β₀) μ

/-- Under `NormalizationRegularity` at `β₀`, each partial derivative `∂g(·; β₀)/∂β_j` is
`μ`-integrable. -/
theorem integrable_modelGradient {k : ℕ} {μ : Measure ℝ} {g : (Fin k → ℝ) → ℝ → ℝ}
    {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ} (hs : s ∈ 𝓝 β₀)
    (h : NormalizationRegularity μ g s β₀) (j : Fin k) :
    Integrable (modelGradient g β₀ j) μ := by
  obtain ⟨bound, hbi, hb⟩ := h.dominated
  refine Integrable.mono' hbi ?_ ?_
  · exact h.aestronglyMeasurable_deriv.apply_continuousLinearMap _
  · filter_upwards [hb] with y hy
    unfold modelGradient
    calc ‖fderiv ℝ (fun β' => g β' y) β₀ (Pi.single j 1)‖
        ≤ ‖fderiv ℝ (fun β' => g β' y) β₀‖ * ‖(Pi.single j 1 : Fin k → ℝ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ bound y * 1 := by
          have h1 := hy β₀ (mem_of_mem_nhds hs)
          have h2 : ‖(Pi.single j 1 : Fin k → ℝ)‖ ≤ 1 := by
            refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
            by_cases hij : i = j <;> simp [hij]
          exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = bound y := mul_one _

/-- If `g β` integrates to `1` for every `β` in a neighbourhood `s` of `β₀` and differentiation
under the integral sign is justified (`NormalizationRegularity`), then
`∫ ∂g(y; β₀)/∂β_j dμ = 0`. -/
theorem integral_modelGradient_eq_zero {k : ℕ} {μ : Measure ℝ} {g : (Fin k → ℝ) → ℝ → ℝ}
    {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ} (hs : s ∈ 𝓝 β₀)
    (h : NormalizationRegularity μ g s β₀) (hnorm : ∀ β ∈ s, ∫ y, g β y ∂μ = 1) (j : Fin k) :
    ∫ y, modelGradient g β₀ j y ∂μ = 0 := by
  obtain ⟨bound, hbi, hb⟩ := h.dominated
  have hD : HasFDerivAt (fun β => ∫ y, g β y ∂μ) (∫ y, fderiv ℝ (fun β' => g β' y) β₀ ∂μ) β₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F := g)
      (F' := fun β y => fderiv ℝ (fun β' => g β' y) β) (bound := bound) hs
      h.aestronglyMeasurable_nhds h.integrable h.aestronglyMeasurable_deriv hb hbi
      (by filter_upwards [h.differentiable] with y hy β hβ using (hy β hβ).hasFDerivAt)
  have hconst : HasFDerivAt (fun β : Fin k → ℝ => ∫ y, g β y ∂μ)
      (0 : (Fin k → ℝ) →L[ℝ] ℝ) β₀ :=
    (hasFDerivAt_const (1 : ℝ) β₀).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hs hnorm)
  have h0 := hD.unique hconst
  have hint : Integrable (fun y => fderiv ℝ (fun β' => g β' y) β₀) μ := by
    refine Integrable.mono' hbi h.aestronglyMeasurable_deriv ?_
    filter_upwards [hb] with y hy using hy β₀ (mem_of_mem_nhds hs)
  have := congrArg (fun L => L (Pi.single j 1)) h0
  simp only [zero_apply] at this
  rw [ContinuousLinearMap.integral_apply hint] at this
  exact this

/-- When `g β` integrates to one for `β` near `β₀` (as a density does), adding any constant `c` to
the bracket of the moment leaves the integrated moment unchanged:
`∫ ∂g/∂β_j * (bracket + c) dμ = ∫ ∂g/∂β_j * bracket dμ`. -/
theorem integral_modelGradient_mul_add_const {k : ℕ} {μ : Measure ℝ} {g : (Fin k → ℝ) → ℝ → ℝ}
    {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ} (hs : s ∈ 𝓝 β₀)
    (h : NormalizationRegularity μ g s β₀) (hnorm : ∀ β ∈ s, ∫ y, g β y ∂μ = 1) (j : Fin k)
    (B : ℝ → ℝ) (c : ℝ) :
    ∫ y, modelGradient g β₀ j y * (B y + c) ∂μ = ∫ y, modelGradient g β₀ j y * B y ∂μ := by
  have hint := integrable_modelGradient hs h j
  have hz := integral_modelGradient_eq_zero hs h hnorm j
  have hsplit : ∀ y, modelGradient g β₀ j y * (B y + c) =
      modelGradient g β₀ j y * B y + c * modelGradient g β₀ j y := by intro y; ring
  simp_rw [hsplit]
  by_cases hB : Integrable (fun y => modelGradient g β₀ j y * B y) μ
  · rw [integral_add hB (hint.const_mul c), integral_const_mul, hz]; ring
  · have hB' : ¬ Integrable (fun y => modelGradient g β₀ j y * B y +
        c * modelGradient g β₀ j y) μ := fun hh => hB (by
      refine (hh.sub (hint.const_mul c)).congr ?_
      filter_upwards with y
      simp)
    rw [integral_undef hB, integral_undef hB']

/-- The moment of the Kullback–Leibler divergence in the source's form: when `g β` integrates to
one for `β` near `β₀` and is nonzero `μ`-almost everywhere at `β₀`,
`m_j(β₀) = ∫ ∂g/∂β_j * (1 - p / g) dμ`, equal to `∫ ∂g/∂β_j * (-(p / g)) dμ` of
`projectionMoment_kl`. -/
theorem projectionMoment_kl_eq_source_form {k : ℕ} (μ : Measure ℝ) (p : ℝ → ℝ)
    {g : (Fin k → ℝ) → ℝ → ℝ} {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ} (hs : s ∈ 𝓝 β₀)
    (h : NormalizationRegularity μ g s β₀) (hnorm : ∀ β ∈ s, ∫ y, g β y ∂μ = 1)
    (hne : ∀ᵐ y ∂μ, g β₀ y ≠ 0) (j : Fin k) :
    projectionMoment μ klDiscrepancy klDeriv p g β₀ j =
      ∫ y, modelGradient g β₀ j y * (1 - p y / g β₀ y) ∂μ := by
  rw [projectionMoment_kl μ p g β₀ hne j,
    ← integral_modelGradient_mul_add_const hs h hnorm j _ 1]
  refine integral_congr_ae ?_
  filter_upwards with y
  ring

/-! ### Example 1b: truncated series with the squared `L²` distance -/

/-- The truncated series model `g(y; β) = q(y) + ∑ⱼ βⱼ bⱼ(y)` of Example 1b of the source, for a
base function `q` and basis functions `b`. -/
noncomputable def truncatedSeries {k : ℕ} (q : ℝ → ℝ) (b : Fin k → ℝ → ℝ) (β : Fin k → ℝ)
    (y : ℝ) : ℝ := q y + ∑ j, β j * b j y

/-- `β ↦ truncatedSeries q b β y` is affine with derivative `∑ⱼ bⱼ(y) • (β ↦ βⱼ)`. -/
theorem hasFDerivAt_truncatedSeries {k : ℕ} (q : ℝ → ℝ) (b : Fin k → ℝ → ℝ) (y : ℝ)
    (β : Fin k → ℝ) :
    HasFDerivAt (fun β' => truncatedSeries q b β' y)
      (∑ j, b j y • (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ)) β := by
  have : (fun β' => truncatedSeries q b β' y) = fun β' =>
      q y + (∑ j, b j y • (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ)) β' := by
    ext β'; simp [truncatedSeries, mul_comm]
  rw [this]
  exact (ContinuousLinearMap.hasFDerivAt _).const_add _

/-- For the truncated series model, `∂g(y; β)/∂β_j = b_j(y)`. -/
theorem modelGradient_truncatedSeries {k : ℕ} (q : ℝ → ℝ) (b : Fin k → ℝ → ℝ) (β : Fin k → ℝ)
    (j : Fin k) (y : ℝ) : modelGradient (truncatedSeries q b) β j y = b j y := by
  unfold modelGradient
  rw [(hasFDerivAt_truncatedSeries q b y β).fderiv]
  simp [Pi.single_apply]

/-- **Example 1b** with the squared `L²(μ)` distance (Corollary 2, first part, applied to the
truncated series): a minimizer `β₀` in the interior of `Θ` of the distance of `squaredL2Discrepancy`
over `Θ`, which is `‖p - g(·; β)‖²_{L²(μ)}` when `Θ ⊆ admissibleParameters`,
`g(y; β) = q(y) + ∑ⱼ βⱼ bⱼ(y)`, satisfies `∫ bⱼ(y) {q(y) + β₀ᵀb(y) - p(y)} dμ = 0` for every `j`.
Besides `MomentRegularity` it needs `g(y; β) ≠ 0` for `μ`-almost every `y`, for `β` near `β₀` (the
discrepancy function `(p - q)²/q` is not differentiable at `q = 0`). Taking `μ` to be Lebesgue
measure on the support of the outcome, such as `[0, 1]`, makes this the source's setting. -/
theorem truncatedSeries_orthogonality {k : ℕ} (μ : Measure ℝ) (Θ : Set (Fin k → ℝ))
    (q p : ℝ → ℝ) (b : Fin k → ℝ → ℝ) {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ}
    (hΘ : Θ ∈ 𝓝 β₀) (hs : s ∈ 𝓝 β₀)
    (hne : ∀ᵐ y ∂μ, ∀ β ∈ s, truncatedSeries q b β y ≠ 0)
    (hreg : MomentRegularity μ squaredL2Discrepancy squaredL2Deriv p (truncatedSeries q b) s β₀)
    (hβ₀ : β₀ ∈ projectionSet μ Θ squaredL2Discrepancy p (truncatedSeries q b)) (j : Fin k) :
    ∫ y, b j y * (truncatedSeries q b β₀ y - p y) ∂μ = 0 := by
  have hm := projectionMoment_eq_zero hΘ hs
    (Filter.Eventually.of_forall fun y β _ =>
      (hasFDerivAt_truncatedSeries q b y β).differentiableAt)
    (by filter_upwards [hne] with y hy β hβ using hasDerivAt_squaredL2Discrepancy (hy β hβ))
    hreg hβ₀ j
  rw [projectionMoment_squaredL2 μ p _ β₀
    (by filter_upwards [hne] with y hy using hy β₀ (mem_of_mem_nhds hs)) j] at hm
  simp_rw [modelGradient_truncatedSeries] at hm
  have : ∫ y, b j y * (2 * (truncatedSeries q b β₀ y - p y)) ∂μ =
      2 * ∫ y, b j y * (truncatedSeries q b β₀ y - p y) ∂μ := by
    rw [← integral_const_mul]; congr 1; ext y; ring
  rw [this] at hm
  linarith

/-! ### Example 1a: exponential family with the Kullback–Leibler divergence -/

/-- The log-normalizer `C(β) = log ∫ exp{βᵀ b(y)} dμ(y)` of Example 1a of the source (the Bochner
integral, `0` if `y ↦ exp{βᵀ b(y)}` is not `μ`-integrable). -/
noncomputable def expFamilyLogPartition {k : ℕ} (μ : Measure ℝ) (b : Fin k → ℝ → ℝ)
    (β : Fin k → ℝ) : ℝ :=
  Real.log (∫ y, Real.exp (∑ j, β j * b j y) ∂μ)

/-- The exponential family `g(y; β) = exp{βᵀ b(y) - C(β)}` of Example 1a of the source, with
`C = expFamilyLogPartition μ b`: a density with respect to `μ` when `y ↦ exp{βᵀ b(y)}` is
`μ`-integrable and `μ ≠ 0` (`integral_expFamily`). -/
noncomputable def expFamily {k : ℕ} (μ : Measure ℝ) (b : Fin k → ℝ → ℝ) (β : Fin k → ℝ)
    (y : ℝ) : ℝ :=
  Real.exp (∑ j, β j * b j y - expFamilyLogPartition μ b β)

/-- The exponential family is positive. -/
theorem expFamily_pos {k : ℕ} (μ : Measure ℝ) (b : Fin k → ℝ → ℝ) (β : Fin k → ℝ) (y : ℝ) :
    0 < expFamily μ b β y := Real.exp_pos _

/-- If `y ↦ exp{βᵀ b(y)}` is `μ`-integrable and `μ ≠ 0`, the exponential family member
`g(·; β)` integrates to one. -/
theorem integral_expFamily {k : ℕ} (μ : Measure ℝ) [NeZero μ] (b : Fin k → ℝ → ℝ)
    (β : Fin k → ℝ) (hZ : Integrable (fun y => Real.exp (∑ j, β j * b j y)) μ) :
    ∫ y, expFamily μ b β y ∂μ = 1 := by
  have hpos := integral_exp_pos (μ := μ) hZ
  have : ∀ y, expFamily μ b β y = (∫ y, Real.exp (∑ j, β j * b j y) ∂μ)⁻¹ *
      Real.exp (∑ j, β j * b j y) := by
    intro y
    unfold expFamily expFamilyLogPartition
    rw [Real.exp_sub, Real.exp_log hpos, div_eq_inv_mul, mul_comm]
  simp_rw [this]
  rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-- If `y ↦ exp{βᵀ b(y)}` is `μ`-integrable and `μ ≠ 0`, the member `g(·; β)` of the exponential
family is a probability density for `μ`. -/
theorem expFamily_mem_densityParameters {k : ℕ} (μ : Measure ℝ) [NeZero μ] (b : Fin k → ℝ → ℝ)
    (β : Fin k → ℝ) (hZ : Integrable (fun y => Real.exp (∑ j, β j * b j y)) μ) :
    β ∈ densityParameters μ (expFamily μ b) := by
  refine ⟨Filter.Eventually.of_forall fun y => (expFamily_pos μ b β y).le, ?_,
    integral_expFamily μ b β hZ⟩
  have : expFamily μ b β = fun y =>
      (∫ y, Real.exp (∑ j, β j * b j y) ∂μ)⁻¹ * Real.exp (∑ j, β j * b j y) := by
    funext y
    have hpos := integral_exp_pos (μ := μ) hZ
    unfold expFamily expFamilyLogPartition
    rw [Real.exp_sub, Real.exp_log hpos, div_eq_inv_mul, mul_comm]
  rw [this]
  exact hZ.const_mul _

/-- Derivative of the exponential family in `β`, when the log-normalizer is differentiable at
`β`: `∂g/∂β = g (b(y) - ∇C(β))`. -/
theorem hasFDerivAt_expFamily {k : ℕ} (μ : Measure ℝ) (b : Fin k → ℝ → ℝ) (y : ℝ)
    (β : Fin k → ℝ) (hC : DifferentiableAt ℝ (expFamilyLogPartition μ b) β) :
    HasFDerivAt (fun β' => expFamily μ b β' y)
      (expFamily μ b β y • ((∑ j, b j y • (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ)) -
        fderiv ℝ (expFamilyLogPartition μ b) β)) β := by
  have hL : HasFDerivAt (fun β' : Fin k → ℝ => ∑ j, β' j * b j y)
      (∑ j, b j y • (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ)) β := by
    have : (fun β' : Fin k → ℝ => ∑ j, β' j * b j y) =
        fun β' => (∑ j, b j y • (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ)) β' := by
      ext β'; simp [mul_comm]
    rw [this]; exact ContinuousLinearMap.hasFDerivAt _
  exact (hL.sub hC.hasFDerivAt).exp

/-- `∂g(y; β)/∂β_j = g(y; β) (b_j(y) - ∂C(β)/∂β_j)` for the exponential family. -/
theorem modelGradient_expFamily {k : ℕ} (μ : Measure ℝ) (b : Fin k → ℝ → ℝ) (β : Fin k → ℝ)
    (j : Fin k) (y : ℝ) (hC : DifferentiableAt ℝ (expFamilyLogPartition μ b) β) :
    modelGradient (expFamily μ b) β j y =
      expFamily μ b β y *
        (b j y - fderiv ℝ (expFamilyLogPartition μ b) β (Pi.single j 1)) := by
  unfold modelGradient
  rw [(hasFDerivAt_expFamily μ b y β hC).fderiv]
  simp [Pi.single_apply]

/-- Equation (10) of the source, first equality, for a general target `p`: for the
Kullback–Leibler divergence and the exponential family of Example 1a, with `p` `μ`-integrable with
integral one and `b_j p` integrable, `m_j(β) = ∂C(β)/∂β_j - ∫ b_j(y) p(y) dμ`. (For `p` the
adjusted density of a counterfactual outcome the last integral is `E b_j(Y^a)`; that identification
is in `Domains.Biology.Epidemiology.CounterfactualDensityProjection`.) -/
theorem projectionMoment_kl_expFamily {k : ℕ} (μ : Measure ℝ) (b : Fin k → ℝ → ℝ) (p : ℝ → ℝ)
    (β : Fin k → ℝ) (hC : DifferentiableAt ℝ (expFamilyLogPartition μ b) β)
    (hp : Integrable p μ) (hp1 : ∫ y, p y ∂μ = 1) (j : Fin k)
    (hbp : Integrable (fun y => b j y * p y) μ) :
    projectionMoment μ klDiscrepancy klDeriv p (expFamily μ b) β j =
      fderiv ℝ (expFamilyLogPartition μ b) β (Pi.single j 1) - ∫ y, b j y * p y ∂μ := by
  rw [projectionMoment_kl μ p _ β
    (Filter.Eventually.of_forall fun y => (expFamily_pos μ b β y).ne') j]
  set c := fderiv ℝ (expFamilyLogPartition μ b) β (Pi.single j 1)
  have : ∀ y, modelGradient (expFamily μ b) β j y * (-(p y / expFamily μ b β y)) =
      c * p y - b j y * p y := by
    intro y
    rw [modelGradient_expFamily μ b β j y hC]
    have := (expFamily_pos μ b β y).ne'
    field_simp
    ring
  simp_rw [this]
  rw [integral_sub (hp.const_mul c) hbp, integral_const_mul, hp1, mul_one]

/-- **Example 1a** (moment matching): let `μ ≠ 0` be a reference measure, `p` `μ`-integrable with
integral one and `b_j p` integrable. Suppose `β₀` minimizes the distance of `klDiscrepancy` over a
set `Θ` of parameters, in the interior of `Θ`, for the exponential family `g(y; β) = exp{βᵀ b(y) -
C(β)}`, `C(β) = log ∫ exp{βᵀ b(y)} dμ`. Assume that on a neighbourhood `s` of `β₀`: `C` is
differentiable and `y ↦ exp{βᵀ b(y)}` is `μ`-integrable (so `g(·; β)` is a density); and that
differentiation under the integral sign is justified for the discrepancy (`MomentRegularity`) and
for the normalization (`NormalizationRegularity`). Then `∫ b_j(y) g(y; β₀) dμ = ∫ b_j(y) p(y) dμ`
for every `j`. The distance is the Kullback–Leibler divergence `KL(p, g(·; β))` when `Θ ⊆
admissibleParameters ∩ densityParameters μ (expFamily μ b)` (see the module documentation: `Θ`
must not contain a member that is not a density, such as `β = 0` for Lebesgue measure on `ℝ`,
where `hZ` also fails). The normalization is needed only on `s`. -/
theorem expFamily_moment_matching {k : ℕ} (μ : Measure ℝ) [NeZero μ] (Θ : Set (Fin k → ℝ))
    (b : Fin k → ℝ → ℝ) (p : ℝ → ℝ) {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ}
    (hΘ : Θ ∈ 𝓝 β₀) (hs : s ∈ 𝓝 β₀)
    (hC : ∀ β ∈ s, DifferentiableAt ℝ (expFamilyLogPartition μ b) β)
    (hZ : ∀ β ∈ s, Integrable (fun y => Real.exp (∑ j, β j * b j y)) μ)
    (hnorm : NormalizationRegularity μ (expFamily μ b) s β₀)
    (hreg : MomentRegularity μ klDiscrepancy klDeriv p (expFamily μ b) s β₀)
    (hβ₀ : β₀ ∈ projectionSet μ Θ klDiscrepancy p (expFamily μ b))
    (hp : Integrable p μ) (hp1 : ∫ y, p y ∂μ = 1)
    (hbp : ∀ j, Integrable (fun y => b j y * p y) μ) (j : Fin k) :
    ∫ y, b j y * expFamily μ b β₀ y ∂μ = ∫ y, b j y * p y ∂μ := by
  have hm := projectionMoment_eq_zero hΘ hs
    (Filter.Eventually.of_forall fun y β hβ =>
      (hasFDerivAt_expFamily μ b y β (hC β hβ)).differentiableAt)
    (Filter.Eventually.of_forall fun y β _ =>
      hasDerivAt_klDiscrepancy (expFamily_pos μ b β y).ne')
    hreg hβ₀ j
  rw [projectionMoment_kl_expFamily μ b p β₀ (hC β₀ (mem_of_mem_nhds hs)) hp hp1 j (hbp j)]
    at hm
  have hz := integral_modelGradient_eq_zero hs hnorm
    (fun β hβ => integral_expFamily μ b β (hZ β hβ)) j
  have hint := integrable_modelGradient hs hnorm j
  set c := fderiv ℝ (expFamilyLogPartition μ b) β₀ (Pi.single j 1)
  have h1 : ∀ y, b j y * expFamily μ b β₀ y =
      modelGradient (expFamily μ b) β₀ j y + c * expFamily μ b β₀ y := by
    intro y
    rw [modelGradient_expFamily μ b β₀ j y (hC β₀ (mem_of_mem_nhds hs))]
    ring
  simp_rw [h1]
  rw [integral_add hint (hnorm.integrable.const_mul c), hz, integral_const_mul,
    integral_expFamily μ b β₀ (hZ β₀ (mem_of_mem_nhds hs))]
  linarith

end MathlibExt.Probability.Statistics.DensityProjection
