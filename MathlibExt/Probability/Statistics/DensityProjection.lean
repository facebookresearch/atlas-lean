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

For a target density `p : ℝ → ℝ` (a function of `y`), a parametric model `g β : ℝ → ℝ` with
parameter `β : Fin k → ℝ`, and a discrepancy function `f : ℝ → ℝ → ℝ` of two arguments, the
distance is `discrepancyDistance f p q = ∫ y, f (p y) (q y) * q y` and the projection parameter is a
minimizer of `β ↦ discrepancyDistance f p (g β)` (`projectionSet`, `projectionParameter`). This file
proves that a minimizer solves the moment condition `projectionMoment f f₂' p g β = 0`
(`moment_eq_zero`), where
`projectionMoment f f₂' p g β j =
∫ y, ∂g(y; β)/∂β_j * (f (p y) (g β y) + g β y * f₂' (p y) (g β y))`.
It works out the integrand of the moment (`momentBracket`) for the squared `L²` distance and the
Kullback–Leibler divergence, and the moment equations for a truncated series model with the
squared `L²` distance (`truncatedSeries_orthogonality`) and for an exponential family with the
Kullback–Leibler divergence (`expFamily_moment_matching`).

Nothing here uses probability: `p` is any function. The hypotheses "`g` is differentiable in
`β`" and "`f` is differentiable in its second argument with derivative `f₂'`" are explicit
arguments (`hg`, `hf`) on a neighbourhood `s` of the minimizer; the step "differentiation under
the integral sign is justified" is the explicit hypothesis `MomentRegularity`, the standard
dominated-convergence conditions of Mathlib's
`hasFDerivAt_integral_of_dominated_of_fderiv_le`.

Source: E. H. Kennedy, S. Balakrishnan and L. Wasserman, "Semiparametric counterfactual density
estimation", Biometrika (2023), https://doi.org/10.1093/biomet/asad017, Section 3.1 (eqs. (6)–(8),
Examples 1a, 1b, 2a, 2b, Proposition 1, Corollaries 1–3). Everything that is proved here
beyond the statements as printed (the explicit regularity hypotheses, the pointwise
form of the Kullback–Leibler bracket) is derived here.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.DensityProjection

open MeasureTheory Filter Topology

/-- The discrepancy `D_f(p, q) = ∫ f(p(y), q(y)) q(y) dy` of eq. (7) of the source, for a
discrepancy function `f : ℝ → ℝ → ℝ` with two arguments. The integral is the Bochner integral
with respect to Lebesgue measure, so a non-integrable integrand has the default value `0`. -/
noncomputable def discrepancyDistance (f : ℝ → ℝ → ℝ) (p q : ℝ → ℝ) : ℝ :=
  ∫ y, f (p y) (q y) * q y

/-- The set of all `β₀` that minimize `β ↦ discrepancyDistance f p (g β)` over all
`β : Fin k → ℝ`: the minimizers in eq. (6) of the source, for the model `{g β : β ∈ ℝᵏ}`
(`g β y` is `g(y; β)`). It may be empty, or have several points. -/
def projectionSet {k : ℕ} (f : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (g : (Fin k → ℝ) → ℝ → ℝ) :
    Set (Fin k → ℝ) :=
  {β₀ | ∀ β, discrepancyDistance f p (g β₀) ≤ discrepancyDistance f p (g β)}

/-- The projection parameter `β₀ = arg min_β D_f(p, g(·; β))` of eq. (6): the unique minimizer
when `projectionSet f p g` has exactly one element, and `0` otherwise (a junk value; see
`projectionParameter_mem` and `eq_projectionParameter` for the case that matters). -/
noncomputable def projectionParameter {k : ℕ} (f : ℝ → ℝ → ℝ) (p : ℝ → ℝ)
    (g : (Fin k → ℝ) → ℝ → ℝ) : Fin k → ℝ :=
  open Classical in
  if h : ∃! β, β ∈ projectionSet f p g then h.exists.choose else 0

/-- When the minimizer is unique, the projection parameter is a minimizer. -/
theorem projectionParameter_mem {k : ℕ} {f : ℝ → ℝ → ℝ} {p : ℝ → ℝ}
    {g : (Fin k → ℝ) → ℝ → ℝ} (h : ∃! β, β ∈ projectionSet f p g) :
    projectionParameter f p g ∈ projectionSet f p g := by
  unfold projectionParameter
  split_ifs
  exact h.exists.choose_spec

/-- When the minimizer is unique, it is the projection parameter. -/
theorem eq_projectionParameter {k : ℕ} {f : ℝ → ℝ → ℝ} {p : ℝ → ℝ}
    {g : (Fin k → ℝ) → ℝ → ℝ} {β₀ : Fin k → ℝ} (h : ∃! β, β ∈ projectionSet f p g)
    (hβ₀ : β₀ ∈ projectionSet f p g) : β₀ = projectionParameter f p g :=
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
`∫ ∂g(y; β)/∂β_j * {f(p(y), g(y; β)) + g(y; β) f₂'(p(y), g(y; β))} dy` (a Bochner integral,
`0` if the integrand is not integrable). -/
noncomputable def projectionMoment {k : ℕ} (f f₂' : ℝ → ℝ → ℝ) (p : ℝ → ℝ)
    (g : (Fin k → ℝ) → ℝ → ℝ) (β : Fin k → ℝ) (j : Fin k) : ℝ :=
  ∫ y, modelGradient g β j y * momentBracket f f₂' p g β y

/-- The domination conditions that justify differentiating
`β ↦ discrepancyDistance f p (g β)` under the integral sign at `β₀`, on the neighbourhood `s` of
`β₀`: the integrand `y ↦ f(p y, g β y) g β y`
is a.e.-measurable for `β` near `β₀` and integrable at `β₀`, the claimed derivative of the
integrand, `momentBracket • fderiv (g · y)`, is a.e.-measurable at `β₀` and, for `β ∈ s`,
bounded in norm by an integrable function of `y` not depending on `β`. They are the hypotheses of
Mathlib's `hasFDerivAt_integral_of_dominated_of_fderiv_le`. -/
structure MomentRegularity {k : ℕ} (f f₂' : ℝ → ℝ → ℝ) (p : ℝ → ℝ)
    (g : (Fin k → ℝ) → ℝ → ℝ) (s : Set (Fin k → ℝ)) (β₀ : Fin k → ℝ) : Prop where
  /-- an integrable bound on the derivative of the integrand, uniform for `β ∈ s` -/
  dominated : ∃ bound : ℝ → ℝ, Integrable bound ∧
    ∀ᵐ y, ∀ β ∈ s, ‖momentBracket f f₂' p g β y • fderiv ℝ (fun β' => g β' y) β‖ ≤ bound y
  /-- measurability of the integrand for `β` near `β₀` -/
  aestronglyMeasurable_nhds : ∀ᶠ β in 𝓝 β₀,
    AEStronglyMeasurable (fun y => f (p y) (g β y) * g β y)
  /-- integrability of the integrand at `β₀` -/
  integrable : Integrable (fun y => f (p y) (g β₀ y) * g β₀ y)
  /-- measurability of the derivative of the integrand at `β₀` -/
  aestronglyMeasurable_deriv : AEStronglyMeasurable
    (fun y => momentBracket f f₂' p g β₀ y • fderiv ℝ (fun β' => g β' y) β₀)

/-- Chain rule under the integral sign: under the domination conditions `MomentRegularity`,
`g · y` differentiable in `β` and `f (p y)` having derivative `f₂' (p y) (g β y)` at `g β y`
(for almost every `y` and every `β ∈ s`), the derivative of `β ↦ D_f(p, g(·; β))` at `β₀` is
`∫ momentBracket • fderiv (g · y) β₀ dy`. -/
theorem hasFDerivAt_discrepancy {k : ℕ} {f f₂' : ℝ → ℝ → ℝ} {p : ℝ → ℝ}
    {g : (Fin k → ℝ) → ℝ → ℝ} {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ} (hs : s ∈ 𝓝 β₀)
    (hg : ∀ᵐ y, ∀ β ∈ s, DifferentiableAt ℝ (fun β' => g β' y) β)
    (hf : ∀ᵐ y, ∀ β ∈ s, HasDerivAt (f (p y)) (f₂' (p y) (g β y)) (g β y))
    (h : MomentRegularity f f₂' p g s β₀) :
    HasFDerivAt (fun β => discrepancyDistance f p (g β))
      (∫ y, momentBracket f f₂' p g β₀ y • fderiv ℝ (fun β' => g β' y) β₀) β₀ := by
  obtain ⟨bound, hbi, hb⟩ := h.dominated
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun β y => f (p y) (g β y) * g β y)
    (F' := fun β y => momentBracket f f₂' p g β y • fderiv ℝ (fun β' => g β' y) β)
    (bound := bound) hs h.aestronglyMeasurable_nhds h.integrable h.aestronglyMeasurable_deriv
    hb hbi ?_
  filter_upwards [hg, hf] with y hy1 hy2 β hβ
  have h1 := (hy2 β hβ).comp_hasFDerivAt β (hy1 β hβ).hasFDerivAt
  have h2 := h1.mul (hy1 β hβ).hasFDerivAt
  refine HasFDerivAt.congr_fderiv (f := fun β' => f (p y) (g β' y) * g β' y) h2 ?_
  simp only [momentBracket, Function.comp_apply, add_smul, smul_smul]

/-- **Proposition 1** of the source: a minimizer `β₀` of `β ↦ D_f(p, g(·; β))` over `ℝᵏ` solves
the moment condition `m(β₀) = 0` of eq. (8), `projectionMoment f f₂' p g β₀ j = 0` for every
coordinate `j`.
Hypotheses: `g` is differentiable in `β` and `f` is differentiable in its second argument with
derivative `f₂'` (`hg`, `hf`, near `β₀`), and differentiation under the integral sign is
justified (`MomentRegularity`). The parameter space is all of `ℝᵏ`, so the minimizer is
interior. Uniqueness of the minimizer is not needed (it makes `β₀` the projection parameter,
`moment_projectionParameter`). -/
theorem moment_eq_zero {k : ℕ} {f f₂' : ℝ → ℝ → ℝ} {p : ℝ → ℝ}
    {g : (Fin k → ℝ) → ℝ → ℝ} {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ} (hs : s ∈ 𝓝 β₀)
    (hg : ∀ᵐ y, ∀ β ∈ s, DifferentiableAt ℝ (fun β' => g β' y) β)
    (hf : ∀ᵐ y, ∀ β ∈ s, HasDerivAt (f (p y)) (f₂' (p y) (g β y)) (g β y))
    (h : MomentRegularity f f₂' p g s β₀) (hβ₀ : β₀ ∈ projectionSet f p g) (j : Fin k) :
    projectionMoment f f₂' p g β₀ j = 0 := by
  have hD := hasFDerivAt_discrepancy hs hg hf h
  have hmin : IsLocalMin (fun β => discrepancyDistance f p (g β)) β₀ :=
    Filter.Eventually.of_forall fun β => hβ₀ β
  have h0 := hmin.hasFDerivAt_eq_zero hD
  have hint : Integrable
      (fun y => momentBracket f f₂' p g β₀ y • fderiv ℝ (fun β' => g β' y) β₀) := by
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

/-- Proposition 1 for the projection parameter itself: when the minimizer of eq. (6) is unique,
the projection parameter solves the moment condition. Same hypotheses as `moment_eq_zero`,
with the source's uniqueness assumption. -/
theorem moment_projectionParameter {k : ℕ} {f f₂' : ℝ → ℝ → ℝ} {p : ℝ → ℝ}
    {g : (Fin k → ℝ) → ℝ → ℝ} {s : Set (Fin k → ℝ)} (hu : ∃! β, β ∈ projectionSet f p g)
    (hs : s ∈ 𝓝 (projectionParameter f p g))
    (hg : ∀ᵐ y, ∀ β ∈ s, DifferentiableAt ℝ (fun β' => g β' y) β)
    (hf : ∀ᵐ y, ∀ β ∈ s, HasDerivAt (f (p y)) (f₂' (p y) (g β y)) (g β y))
    (h : MomentRegularity f f₂' p g s (projectionParameter f p g)) (j : Fin k) :
    projectionMoment f f₂' p g (projectionParameter f p g) j = 0 :=
  moment_eq_zero hs hg hf h (projectionParameter_mem hu) j

/-! ### The squared `L²` distance and the Kullback–Leibler divergence -/

/-- The discrepancy function `f(p, q) = (p - q)² / q` of Example 2a of the source, for which
`D_f(p, q) = ‖p - q‖₂²` when `q ≠ 0` (`discrepancy_squaredL2`). Division by zero is `0`. -/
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

/-- Example 2a: for `q` nonzero almost everywhere, the discrepancy of `squaredL2Discrepancy` is
the squared `L²` distance `∫ (p - q)² dy`. -/
theorem discrepancy_squaredL2 (p q : ℝ → ℝ) (hq : ∀ᵐ y, q y ≠ 0) :
    discrepancyDistance squaredL2Discrepancy p q = ∫ y, (p y - q y) ^ 2 := by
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
(`moment_add_const`), but the bracket itself is `-p / q`. -/
theorem kl_bracket {p q : ℝ} (hq : q ≠ 0) :
    klDiscrepancy p q + q * klDeriv p q = -(p / q) := by
  unfold klDiscrepancy klDeriv
  field_simp
  ring

/-- Example 2b: for `q` nonzero almost everywhere, the discrepancy of `klDiscrepancy` is
`∫ log (p / q) * p dy`, the Kullback–Leibler divergence. -/
theorem discrepancy_kl (p q : ℝ → ℝ) (hq : ∀ᵐ y, q y ≠ 0) :
    discrepancyDistance klDiscrepancy p q = ∫ y, Real.log (p y / q y) * p y := by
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

/-- **Corollary 2**, first part: for the squared `L²` distance and `g β` nonzero almost
everywhere, `m_j(β) = ∫ ∂g/∂β_j * 2 {g - p} dy`. -/
theorem moment_squaredL2 {k : ℕ} (p : ℝ → ℝ) (g : (Fin k → ℝ) → ℝ → ℝ) (β : Fin k → ℝ)
    (h : ∀ᵐ y, g β y ≠ 0) (j : Fin k) :
    projectionMoment squaredL2Discrepancy squaredL2Deriv p g β j =
      ∫ y, modelGradient g β j y * (2 * (g β y - p y)) := by
  unfold projectionMoment
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [momentBracket_squaredL2 p g β y hy]

/-- The moment for the Kullback–Leibler divergence and `g β` nonzero almost everywhere:
`m_j(β) = ∫ ∂g/∂β_j * (-(p / g)) dy`. -/
theorem moment_kl {k : ℕ} (p : ℝ → ℝ) (g : (Fin k → ℝ) → ℝ → ℝ) (β : Fin k → ℝ)
    (h : ∀ᵐ y, g β y ≠ 0) (j : Fin k) :
    projectionMoment klDiscrepancy klDeriv p g β j =
      ∫ y, modelGradient g β j y * (-(p y / g β y)) := by
  unfold projectionMoment
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [momentBracket_kl p g β y hy]

/-! ### Constants in the bracket drop out when the model integrates to one -/

/-- The domination conditions that justify differentiating `β ↦ ∫ g β y dy` under the integral
sign at `β₀` on the neighbourhood `s`: `g · y` is differentiable on `s` for almost every `y`
with derivative bounded by an integrable function, `g β` is a.e.-measurable for `β` near `β₀` and
integrable at `β₀`, and `y ↦ fderiv (g · y) β₀` is a.e.-measurable. -/
structure NormalizationRegularity {k : ℕ} (g : (Fin k → ℝ) → ℝ → ℝ) (s : Set (Fin k → ℝ))
    (β₀ : Fin k → ℝ) : Prop where
  /-- differentiability in `β` -/
  differentiable : ∀ᵐ y, ∀ β ∈ s, DifferentiableAt ℝ (fun β' => g β' y) β
  /-- an integrable bound on the derivative, uniform for `β ∈ s` -/
  dominated : ∃ bound : ℝ → ℝ, Integrable bound ∧
    ∀ᵐ y, ∀ β ∈ s, ‖fderiv ℝ (fun β' => g β' y) β‖ ≤ bound y
  /-- measurability of `g β` for `β` near `β₀` -/
  aestronglyMeasurable_nhds : ∀ᶠ β in 𝓝 β₀, AEStronglyMeasurable (g β)
  /-- integrability of `g β₀` -/
  integrable : Integrable (g β₀)
  /-- measurability of the derivative at `β₀` -/
  aestronglyMeasurable_deriv : AEStronglyMeasurable (fun y => fderiv ℝ (fun β' => g β' y) β₀)

/-- Under `NormalizationRegularity` at `β₀`, each partial derivative `∂g(·; β₀)/∂β_j` is
integrable. -/
theorem integrable_modelGradient {k : ℕ} {g : (Fin k → ℝ) → ℝ → ℝ} {s : Set (Fin k → ℝ)}
    {β₀ : Fin k → ℝ} (hs : s ∈ 𝓝 β₀) (h : NormalizationRegularity g s β₀) (j : Fin k) :
    Integrable (modelGradient g β₀ j) := by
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

/-- If every `g β` integrates to `1` and differentiation under the integral sign is justified
(`NormalizationRegularity`), then `∫ ∂g(y; β₀)/∂β_j dy = 0`. -/
theorem integral_modelGradient_eq_zero {k : ℕ} {g : (Fin k → ℝ) → ℝ → ℝ}
    {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ} (hs : s ∈ 𝓝 β₀)
    (h : NormalizationRegularity g s β₀) (hnorm : ∀ β, ∫ y, g β y = 1) (j : Fin k) :
    ∫ y, modelGradient g β₀ j y = 0 := by
  obtain ⟨bound, hbi, hb⟩ := h.dominated
  have hD : HasFDerivAt (fun β => ∫ y, g β y) (∫ y, fderiv ℝ (fun β' => g β' y) β₀) β₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (F := g)
      (F' := fun β y => fderiv ℝ (fun β' => g β' y) β) (bound := bound) hs
      h.aestronglyMeasurable_nhds h.integrable h.aestronglyMeasurable_deriv hb hbi
      (by filter_upwards [h.differentiable] with y hy β hβ using (hy β hβ).hasFDerivAt)
  have hconst : HasFDerivAt (fun β : Fin k → ℝ => ∫ y, g β y)
      (0 : (Fin k → ℝ) →L[ℝ] ℝ) β₀ := by
    have : (fun β : Fin k → ℝ => ∫ y, g β y) = fun _ => 1 := funext hnorm
    rw [this]; exact hasFDerivAt_const _ _
  have h0 := hD.unique hconst
  have hint : Integrable (fun y => fderiv ℝ (fun β' => g β' y) β₀) := by
    refine Integrable.mono' hbi h.aestronglyMeasurable_deriv ?_
    filter_upwards [hb] with y hy using hy β₀ (mem_of_mem_nhds hs)
  have := congrArg (fun L => L (Pi.single j 1)) h0
  simp only [zero_apply] at this
  rw [ContinuousLinearMap.integral_apply hint] at this
  exact this

/-- When every `g β` is a density, adding any constant `c` to the bracket of the moment leaves
the integrated moment unchanged: `∫ ∂g/∂β_j * (bracket + c) = ∫ ∂g/∂β_j * bracket`. -/
theorem integral_modelGradient_mul_add_const {k : ℕ} {g : (Fin k → ℝ) → ℝ → ℝ}
    {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ} (hs : s ∈ 𝓝 β₀)
    (h : NormalizationRegularity g s β₀) (hnorm : ∀ β, ∫ y, g β y = 1) (j : Fin k)
    (B : ℝ → ℝ) (c : ℝ) :
    ∫ y, modelGradient g β₀ j y * (B y + c) = ∫ y, modelGradient g β₀ j y * B y := by
  have hint := integrable_modelGradient hs h j
  have hz := integral_modelGradient_eq_zero hs h hnorm j
  have hsplit : ∀ y, modelGradient g β₀ j y * (B y + c) =
      modelGradient g β₀ j y * B y + c * modelGradient g β₀ j y := by intro y; ring
  simp_rw [hsplit]
  by_cases hB : Integrable fun y => modelGradient g β₀ j y * B y
  · rw [integral_add hB (hint.const_mul c), integral_const_mul, hz]; ring
  · have hB' : ¬ Integrable fun y => modelGradient g β₀ j y * B y +
        c * modelGradient g β₀ j y := fun hh => hB (by
      refine (hh.sub (hint.const_mul c)).congr ?_
      filter_upwards with y
      simp)
    rw [integral_undef hB, integral_undef hB']

/-- The moment of the Kullback–Leibler divergence in the source's form: when every `g β` is a
density with `NormalizationRegularity`, `m_j(β₀) = ∫ ∂g/∂β_j * (1 - p / g) dy`, equal to
`∫ ∂g/∂β_j * (-(p / g)) dy` of `moment_kl`. -/
theorem moment_kl_eq_source_form {k : ℕ} (p : ℝ → ℝ) {g : (Fin k → ℝ) → ℝ → ℝ}
    {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ} (hs : s ∈ 𝓝 β₀)
    (h : NormalizationRegularity g s β₀) (hnorm : ∀ β, ∫ y, g β y = 1)
    (hne : ∀ᵐ y, g β₀ y ≠ 0) (j : Fin k) :
    projectionMoment klDiscrepancy klDeriv p g β₀ j =
      ∫ y, modelGradient g β₀ j y * (1 - p y / g β₀ y) := by
  rw [moment_kl p g β₀ hne j, ← integral_modelGradient_mul_add_const hs h hnorm j _ 1]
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

/-- **Example 1b** with the squared `L²` distance (Corollary 2, first part, applied to the
truncated series): a minimizer `β₀` of `‖p - g(·; β)‖₂²`, `g(y; β) = q(y) + ∑ⱼ βⱼ bⱼ(y)`, satisfies
`∫ bⱼ(y) {q(y) + β₀ᵀb(y) - p(y)} dy = 0` for every `j`. Besides `MomentRegularity` it needs, near
`β₀`, that `g(y; β) ≠ 0` for almost every `y` (the discrepancy function `(p - q)²/q` is not
differentiable at `q = 0`). -/
theorem truncatedSeries_orthogonality {k : ℕ} (q p : ℝ → ℝ) (b : Fin k → ℝ → ℝ)
    {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ} (hs : s ∈ 𝓝 β₀)
    (hne : ∀ᵐ y, ∀ β ∈ s, truncatedSeries q b β y ≠ 0)
    (hreg : MomentRegularity squaredL2Discrepancy squaredL2Deriv p (truncatedSeries q b) s β₀)
    (hβ₀ : β₀ ∈ projectionSet squaredL2Discrepancy p (truncatedSeries q b)) (j : Fin k) :
    ∫ y, b j y * (truncatedSeries q b β₀ y - p y) = 0 := by
  have hm := moment_eq_zero hs
    (Filter.Eventually.of_forall fun y β _ =>
      (hasFDerivAt_truncatedSeries q b y β).differentiableAt)
    (by filter_upwards [hne] with y hy β hβ using hasDerivAt_squaredL2Discrepancy (hy β hβ))
    hreg hβ₀ j
  rw [moment_squaredL2 p _ β₀
    (by filter_upwards [hne] with y hy using hy β₀ (mem_of_mem_nhds hs)) j] at hm
  simp_rw [modelGradient_truncatedSeries] at hm
  have : ∫ y, b j y * (2 * (truncatedSeries q b β₀ y - p y)) =
      2 * ∫ y, b j y * (truncatedSeries q b β₀ y - p y) := by
    rw [← integral_const_mul]; congr 1; ext y; ring
  rw [this] at hm
  linarith

/-! ### Example 1a: exponential family with the Kullback–Leibler divergence -/

/-- The log-normalizer `C(β) = log ∫ exp{βᵀ b(y)} dy` of Example 1a of the source (the Bochner
integral, `0` if `y ↦ exp{βᵀ b(y)}` is not integrable). -/
noncomputable def expFamilyLogPartition {k : ℕ} (b : Fin k → ℝ → ℝ) (β : Fin k → ℝ) : ℝ :=
  Real.log (∫ y, Real.exp (∑ j, β j * b j y))

/-- The exponential family `g(y; β) = exp{βᵀ b(y) - C(β)}` of Example 1a of the source, with
`C = expFamilyLogPartition b`. -/
noncomputable def expFamily {k : ℕ} (b : Fin k → ℝ → ℝ) (β : Fin k → ℝ) (y : ℝ) : ℝ :=
  Real.exp (∑ j, β j * b j y - expFamilyLogPartition b β)

/-- The exponential family is positive. -/
theorem expFamily_pos {k : ℕ} (b : Fin k → ℝ → ℝ) (β : Fin k → ℝ) (y : ℝ) :
    0 < expFamily b β y := Real.exp_pos _

/-- If `y ↦ exp{βᵀ b(y)}` is integrable, the exponential family member `g(·; β)` integrates to
one. -/
theorem integral_expFamily {k : ℕ} (b : Fin k → ℝ → ℝ) (β : Fin k → ℝ)
    (hZ : Integrable fun y => Real.exp (∑ j, β j * b j y)) : ∫ y, expFamily b β y = 1 := by
  have hpos := integral_exp_pos (μ := volume) hZ
  have : ∀ y, expFamily b β y = (∫ y, Real.exp (∑ j, β j * b j y))⁻¹ *
      Real.exp (∑ j, β j * b j y) := by
    intro y
    unfold expFamily expFamilyLogPartition
    rw [Real.exp_sub, Real.exp_log hpos, div_eq_inv_mul, mul_comm]
  simp_rw [this]
  rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-- Derivative of the exponential family in `β`, when the log-normalizer is differentiable at
`β`: `∂g/∂β = g (b(y) - ∇C(β))`. -/
theorem hasFDerivAt_expFamily {k : ℕ} (b : Fin k → ℝ → ℝ) (y : ℝ) (β : Fin k → ℝ)
    (hC : DifferentiableAt ℝ (expFamilyLogPartition b) β) :
    HasFDerivAt (fun β' => expFamily b β' y)
      (expFamily b β y • ((∑ j, b j y • (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ)) -
        fderiv ℝ (expFamilyLogPartition b) β)) β := by
  have hL : HasFDerivAt (fun β' : Fin k → ℝ => ∑ j, β' j * b j y)
      (∑ j, b j y • (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ)) β := by
    have : (fun β' : Fin k → ℝ => ∑ j, β' j * b j y) =
        fun β' => (∑ j, b j y • (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ)) β' := by
      ext β'; simp [mul_comm]
    rw [this]; exact ContinuousLinearMap.hasFDerivAt _
  exact (hL.sub hC.hasFDerivAt).exp

/-- `∂g(y; β)/∂β_j = g(y; β) (b_j(y) - ∂C(β)/∂β_j)` for the exponential family. -/
theorem modelGradient_expFamily {k : ℕ} (b : Fin k → ℝ → ℝ) (β : Fin k → ℝ) (j : Fin k)
    (y : ℝ) (hC : DifferentiableAt ℝ (expFamilyLogPartition b) β) :
    modelGradient (expFamily b) β j y =
      expFamily b β y * (b j y - fderiv ℝ (expFamilyLogPartition b) β (Pi.single j 1)) := by
  unfold modelGradient
  rw [(hasFDerivAt_expFamily b y β hC).fderiv]
  simp [Pi.single_apply]

/-- **Corollary 3**, equation (10) of the source: for the Kullback–Leibler divergence and the
exponential family of Example 1a, with `p` integrable with integral one and `b_j p` integrable,
`m_j(β) = ∂C(β)/∂β_j - ∫ b_j(y) p(y) dy`. -/
theorem moment_kl_expFamily {k : ℕ} (b : Fin k → ℝ → ℝ) (p : ℝ → ℝ) (β : Fin k → ℝ)
    (hC : DifferentiableAt ℝ (expFamilyLogPartition b) β) (hp : Integrable p) (hp1 : ∫ y, p y = 1)
    (j : Fin k) (hbp : Integrable fun y => b j y * p y) :
    projectionMoment klDiscrepancy klDeriv p (expFamily b) β j =
      fderiv ℝ (expFamilyLogPartition b) β (Pi.single j 1) - ∫ y, b j y * p y := by
  rw [moment_kl p _ β (Filter.Eventually.of_forall fun y => (expFamily_pos b β y).ne') j]
  set c := fderiv ℝ (expFamilyLogPartition b) β (Pi.single j 1)
  have : ∀ y, modelGradient (expFamily b) β j y * (-(p y / expFamily b β y)) =
      c * p y - b j y * p y := by
    intro y
    rw [modelGradient_expFamily b β j y hC]
    have := (expFamily_pos b β y).ne'
    field_simp
    ring
  simp_rw [this]
  rw [integral_sub (hp.const_mul c) hbp, integral_const_mul, hp1, mul_one]

/-- **Example 1a** (moment matching): let `p` be integrable with integral one and
`b_j p` integrable. Suppose `β₀` minimizes the Kullback–Leibler divergence `KL(p, g(·; β))` over the
exponential family `g(y; β) = exp{βᵀ b(y) - C(β)}`, the log-normalizer `C` is differentiable near
`β₀`, `y ↦ exp{βᵀ b(y)}` is integrable for every `β`, and differentiation under the integral sign
is justified for the KL discrepancy (`MomentRegularity`) and for the normalization
(`NormalizationRegularity`). Then `∫ b_j(y) g(y; β₀) dy = ∫ b_j(y) p(y) dy` for every `j`. -/
theorem expFamily_moment_matching {k : ℕ} (b : Fin k → ℝ → ℝ) (p : ℝ → ℝ)
    {s : Set (Fin k → ℝ)} {β₀ : Fin k → ℝ} (hs : s ∈ 𝓝 β₀)
    (hC : ∀ β ∈ s, DifferentiableAt ℝ (expFamilyLogPartition b) β)
    (hZ : ∀ β : Fin k → ℝ, Integrable fun y => Real.exp (∑ j, β j * b j y))
    (hnorm : NormalizationRegularity (expFamily b) s β₀)
    (hreg : MomentRegularity klDiscrepancy klDeriv p (expFamily b) s β₀)
    (hβ₀ : β₀ ∈ projectionSet klDiscrepancy p (expFamily b))
    (hp : Integrable p) (hp1 : ∫ y, p y = 1) (hbp : ∀ j, Integrable fun y => b j y * p y)
    (j : Fin k) :
    ∫ y, b j y * expFamily b β₀ y = ∫ y, b j y * p y := by
  have hm := moment_eq_zero hs
    (Filter.Eventually.of_forall fun y β hβ =>
      (hasFDerivAt_expFamily b y β (hC β hβ)).differentiableAt)
    (Filter.Eventually.of_forall fun y β _ =>
      hasDerivAt_klDiscrepancy (expFamily_pos b β y).ne')
    hreg hβ₀ j
  rw [moment_kl_expFamily b p β₀ (hC β₀ (mem_of_mem_nhds hs)) hp hp1 j (hbp j)] at hm
  have hz := integral_modelGradient_eq_zero hs hnorm
    (fun β => integral_expFamily b β (hZ β)) j
  have hint := integrable_modelGradient hs hnorm j
  set c := fderiv ℝ (expFamilyLogPartition b) β₀ (Pi.single j 1)
  have h1 : ∀ y, b j y * expFamily b β₀ y =
      modelGradient (expFamily b) β₀ j y + c * expFamily b β₀ y := by
    intro y
    rw [modelGradient_expFamily b β₀ j y (hC β₀ (mem_of_mem_nhds hs))]
    ring
  simp_rw [h1]
  rw [integral_add hint (hnorm.integrable.const_mul c), hz, integral_const_mul,
    integral_expFamily b β₀ (hZ β₀)]
  linarith

end MathlibExt.Probability.Statistics.DensityProjection
