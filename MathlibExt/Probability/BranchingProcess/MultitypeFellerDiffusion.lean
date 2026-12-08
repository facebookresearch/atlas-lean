/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import MathlibExt.Probability.BranchingProcess.FellerDiffusion
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Neutral multitype Feller diffusions

A population of `d` types, with `Xᵢ(t) ≥ 0` the mass of type `i`, is a **neutral multitype Feller
diffusion** with diffusion coefficient `b`, growth rate `r` and type-change rate matrix `γ` when its
generator is

`(𝓛 f)(x) = b ∑ᵢ xᵢ ∂²f/∂xᵢ²(x) + r ∑ᵢ xᵢ ∂f/∂xᵢ(x) + ∑ᵢ ∑ⱼ γⱼᵢ xⱼ ∂f/∂xᵢ(x)`

on `ℝ_+^d` (`generator`): every type has the diffusion coefficient and the growth rate of Feller's
branching diffusion `b x f'' + r x f'` (`MathlibExt.Probability.FellerBranchingDiffusion`), and the
last term moves mass from type `j` to type `i` at rate `γⱼᵢ`. Burden and Griffiths (2023,
Section 2, Eq. (3); equations and sections are numbered as in arXiv:2107.13197v3 throughout) study
it with `b = 1/2`, Malthusian growth parameter `α = r` and a mutation rate matrix `γ`, as the
diffusion limit of a multitype Bienaymé–Galton–Watson process, and call it a particular case of
multitype continuous-state branching processes (their Section 1).

Burden and Griffiths derive a partial differential equation for the Laplace transform of `X(t)`
(their Eq. (5)) from the equation `d/dt E[f(X(t))] = E[(𝓛 f)(X(t))]` for the laws of `X(t)` (their
Eq. (4), which they call a standard backward Kolmogorov equation), applied to the exponentials
`f(x) = e^{-φ·x}` with `φᵢ > 0` (`laplaceTest`). As an equation for the laws `μ_t` of `X(t)` from a
fixed starting point, `d/dt ∫ f dμ_t = ∫ 𝓛 f dμ_t` is the Kolmogorov forward equation in weak form,
`P_t' = P_t 𝓛` applied to `δ_{x₀}`. `SolvesForwardEquation b r γ x₀ μ` asks it, on these
exponentials, of a family `μ` of probability measures on `ℝ_+^d` started at `δ_{x₀}`. On the
exponentials the generator acts through the branching mechanism `ψ` (`branchingMechanism`):
`𝓛 e^{-φ·x} = (x · ψ(φ)) e^{-φ·x}` with `ψⱼ(φ) = b φⱼ² - r φⱼ - ∑ᵢ γⱼᵢ φᵢ`
(`generator_laplaceTest`). For one type and `γ = 0`, the laws of Feller's branching diffusion with
the same `b` and `r` solve the forward equation (`solvesForwardEquation_transitionKernel`).

The population is extinct when its total mass `∑ᵢ Xᵢ(t)` is `0`; `survivalLaplace ν φ` is the
Laplace transform at `φ` of a measure `ν` conditioned on a positive total mass.

## Main definitions

* `generator b r γ f x`: the generator `𝓛`, with Mathlib's line derivatives along the coordinate
  axes.
* `laplaceTest φ x`: the exponential test function `e^{-φ·x}`.
* `branchingMechanism b r γ φ`: the vector `ψ(φ)`.
* `SolvesForwardEquation b r γ x₀ μ`: `μ` solves the Kolmogorov forward equation on the
  exponentials, started at `x₀`.
* `survivalLaplace ν φ`: the Laplace transform of `ν` conditioned on a positive total mass.

## Main results

* `generator_laplaceTest`: `𝓛 e^{-φ·x} = (x · ψ(φ)) e^{-φ·x}` at every `x ∈ ℝ^d`.
* `solvesForwardEquation_transitionKernel`: for one type and `γ = 0`, the laws of Feller's
  branching diffusion solve the forward equation.

## References

* C. J. Burden and R. C. Griffiths, *The stationary and quasi-stationary properties of neutral
  multi-type branching process diffusions*, Stochastic Models 39 (2023), 185–218,
  doi:10.1080/15326349.2022.2083167; numbered as in arXiv:2107.13197v3, Sections 1 and 2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal

namespace MathlibExt.Probability.MultitypeFellerDiffusion

variable {d : ℕ}

/-- The generator of the neutral multitype Feller diffusion with diffusion coefficient `b`, growth
rate `r` and type-change rate matrix `γ`:

`(𝓛 f)(x) = b ∑ᵢ xᵢ ∂²f/∂xᵢ²(x) + r ∑ᵢ xᵢ ∂f/∂xᵢ(x) + ∑ᵢ ∑ⱼ γⱼᵢ xⱼ ∂f/∂xᵢ(x)`,

Eq. (3) of Burden and Griffiths (2023, numbered as in arXiv:2107.13197v3) for `b = 1/2` and
`r = α`. The partial derivatives are Mathlib's line derivatives along the coordinate axes,
`∂f/∂xᵢ(x) = lineDeriv ℝ f x (Pi.single i 1)`, which are `0` where the derivative does not exist,
and `∂²f/∂xᵢ²` applies `lineDeriv` twice. The intended arguments are `x ∈ ℝ_+^d`, twice
differentiable `f`, `b > 0`, real `r` and a rate matrix `γ` (`ProbabilityTheory.IsRateMatrix`); the
definition accepts any `f`, `x`, `b`, `r` and `γ`. -/
noncomputable def generator (b r : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  b * ∑ i, x i * lineDeriv ℝ (fun y => lineDeriv ℝ f y (Pi.single i 1)) x (Pi.single i 1) +
    r * ∑ i, x i * lineDeriv ℝ f x (Pi.single i 1) +
    ∑ i, ∑ j, γ j i * x j * lineDeriv ℝ f x (Pi.single i 1)

/-- The exponential test function `x ↦ e^{-φ·x}`, where `φ·x = ∑ᵢ φᵢ xᵢ`: its integral against a
measure `ν` on `ℝ^d` is the Laplace transform of `ν` at `φ`. -/
noncomputable def laplaceTest (φ x : Fin d → ℝ) : ℝ :=
  Real.exp (-(φ ⬝ᵥ x))

/-- The branching mechanism of the neutral multitype Feller diffusion with diffusion coefficient
`b`, growth rate `r` and type-change rate matrix `γ`: the vector
`ψⱼ(φ) = b φⱼ² - r φⱼ - ∑ᵢ γⱼᵢ φᵢ` for `j = 1, …, d`. The definition accepts any real `b`, `r`,
matrix `γ` and vector `φ`. -/
noncomputable def branchingMechanism (b r : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (φ : Fin d → ℝ) :
    Fin d → ℝ :=
  fun j => b * φ j ^ 2 - r * φ j - (γ *ᵥ φ) j

-- The line derivative of `e^{-φ·x}` in the direction `v` is `-(φ·v) e^{-φ·x}`, at every point `x`.
theorem hasLineDerivAt_laplaceTest (φ x v : Fin d → ℝ) :
    HasLineDerivAt ℝ (laplaceTest φ) (-(φ ⬝ᵥ v) * laplaceTest φ x) x v := by
  have hdot : HasDerivAt (fun t : ℝ => φ ⬝ᵥ (x + t • v)) (φ ⬝ᵥ v) 0 := by
    have h : (fun t : ℝ => φ ⬝ᵥ (x + t • v)) = fun t => φ ⬝ᵥ x + t * (φ ⬝ᵥ v) := by
      funext t
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [h]
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (φ ⬝ᵥ v)).const_add (φ ⬝ᵥ x)
  have h := hdot.neg.exp
  simp only [Pi.neg_apply, zero_smul, add_zero] at h
  unfold HasLineDerivAt laplaceTest
  convert h using 1
  ring

-- The first line derivative of `e^{-φ·x}` in the direction `v`.
theorem lineDeriv_laplaceTest (φ x v : Fin d → ℝ) :
    lineDeriv ℝ (laplaceTest φ) x v = -(φ ⬝ᵥ v) * laplaceTest φ x :=
  (hasLineDerivAt_laplaceTest φ x v).lineDeriv

-- The second line derivative of `e^{-φ·x}` in the direction `v` is `(φ·v)² e^{-φ·x}`.
theorem lineDeriv_lineDeriv_laplaceTest (φ x v : Fin d → ℝ) :
    lineDeriv ℝ (fun y => lineDeriv ℝ (laplaceTest φ) y v) x v =
      (φ ⬝ᵥ v) ^ 2 * laplaceTest φ x := by
  simp only [lineDeriv_laplaceTest]
  have h : HasDerivAt (fun t : ℝ => -(φ ⬝ᵥ v) * laplaceTest φ (x + t • v))
      (-(φ ⬝ᵥ v) * (-(φ ⬝ᵥ v) * laplaceTest φ x)) 0 :=
    HasDerivAt.const_mul (-(φ ⬝ᵥ v)) (hasLineDerivAt_laplaceTest φ x v)
  rw [lineDeriv, h.deriv]
  ring

/-- **The generator on exponentials**: for every real `b`, `r`, matrix `γ` and vectors `φ`, `x`,
`(𝓛 e^{-φ·y})(x) = (x · ψ(φ)) e^{-φ·x}`, where `𝓛 = generator b r γ` and
`ψ = branchingMechanism b r γ`. -/
theorem generator_laplaceTest (b r : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (φ x : Fin d → ℝ) :
    generator b r γ (laplaceTest φ) x = (x ⬝ᵥ branchingMechanism b r γ φ) * laplaceTest φ x := by
  simp only [generator]
  rw [Finset.sum_congr rfl fun i _ => by rw [lineDeriv_lineDeriv_laplaceTest]]
  simp only [lineDeriv_laplaceTest, dotProduct_single, mul_one]
  simp only [branchingMechanism, dotProduct, mulVec]
  rw [Finset.sum_comm (f := fun i j => γ j i * x j * (-φ i * laplaceTest φ x))]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  rw [sub_eq_add_neg _ (∑ i, _), ← Finset.sum_neg_distrib]
  ring_nf

/-- A family `μ` of measures on `ℝ^d` **solves the Kolmogorov forward equation** of the neutral
multitype Feller diffusion with diffusion coefficient `b`, growth rate `r` and type-change rate
matrix `γ`, on the exponentials, started at `x₀`, when

* `μ t` is a probability measure carried by `ℝ_+^d`, for every `t ≥ 0`;
* `μ 0` is the point mass at `x₀`;
* for every `φ` with `φᵢ > 0` for all `i` and every `t ≥ 0`, the Laplace transform
  `s ↦ ∫ e^{-φ·x} dμ_s(x)` has derivative `∫ (𝓛 e^{-φ·y})(x) dμ_t(x)` at `t` within `[0, ∞)`,
  where `𝓛` is `generator b r γ`.

The last condition is the forward equation in weak form, `d/dt ∫ f dμ_t = ∫ 𝓛 f dμ_t`
(`P_t' = P_t 𝓛` applied to `δ_{x₀}`), for the test functions `f(x) = e^{-φ·x}` of the Laplace
transform. Burden and Griffiths (2023, Eqs. (4) and (5), numbered as in arXiv:2107.13197v3) state
this equation for the laws of the diffusion with `b = 1/2` and `r = α`, and call their Eq. (4) a
standard backward Kolmogorov equation. Nothing is asked of `μ t` for `t < 0`. The intended
parameters are `b > 0`, real `r`, a rate matrix `γ` (`ProbabilityTheory.IsRateMatrix`) and
`x₀ ∈ ℝ_+^d`; the structure accepts any real `b`, `r`, matrix `γ` and point `x₀`. -/
structure SolvesForwardEquation (b r : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (μ : ℝ → Measure (Fin d → ℝ)) : Prop where
  /-- `μ t` is a probability measure for every `t ≥ 0`. -/
  isProbabilityMeasure (t : ℝ) (ht : 0 ≤ t) : IsProbabilityMeasure (μ t)
  /-- `μ t` is carried by `ℝ_+^d` for every `t ≥ 0`. -/
  ae_nonneg (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ x ∂μ t, ∀ i, 0 ≤ x i
  /-- The family starts at `x₀`. -/
  initial : μ 0 = Measure.dirac x₀
  /-- The forward equation for the exponential test functions `e^{-φ·x}`, `φᵢ > 0`. -/
  hasDerivWithinAt (φ : Fin d → ℝ) (hφ : ∀ i, 0 < φ i) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∫ x, laplaceTest φ x ∂μ s)
      (∫ x, generator b r γ (laplaceTest φ) x ∂μ t) (Ici 0) t

/-- The Laplace transform at `φ` of a measure `ν` on `ℝ^d` conditioned on a positive total mass
`∑ᵢ xᵢ > 0`: the integral of `e^{-φ·x}` against `ν[|{x | 0 < ∑ᵢ xᵢ}]`, the restriction of `ν` to
`{x | 0 < ∑ᵢ xᵢ}` divided by its mass (`ProbabilityTheory.cond`). When that set has `ν`-measure `0`
or `∞`, the conditioned measure is `0` (`ProbabilityTheory.cond_eq_zero`), and so is this value
(`MeasureTheory.integral_zero_measure`). The definition accepts any measure `ν` and vector `φ`. -/
noncomputable def survivalLaplace (ν : Measure (Fin d → ℝ)) (φ : Fin d → ℝ) : ℝ :=
  ∫ x, laplaceTest φ x ∂(ν[|{x | 0 < ∑ i, x i}])

/-! ### One type: Feller's branching diffusion -/

section Feller

open MathlibExt.Probability.FellerBranchingDiffusion

-- A mass `y ≥ 0` as the state of a population of one type.
private theorem measurable_coe_fin_one :
    Measurable fun y : ℝ≥0 => (fun _ : Fin 1 => (y : ℝ)) :=
  Measurable.of_eval fun _ => measurable_coe_nnreal_real

/-- **Feller's branching diffusion solves the one-type forward equation.** For `b > 0`, every `r`
and `x ≥ 0`, the laws `κ_t(x)` of Feller's branching diffusion with diffusion coefficient `b` and
growth rate `r` (`FellerBranchingDiffusion.transitionKernel`), read on `ℝ^1`, solve the Kolmogorov
forward equation of the neutral multitype Feller diffusion with one type, the same `b` and `r`, and
the type-change rate matrix `0`, started at `x`. -/
theorem solvesForwardEquation_transitionKernel {b : ℝ} (hb : 0 < b) (r : ℝ) (x : ℝ≥0) :
    SolvesForwardEquation b r (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => (x : ℝ))
      (fun t => (transitionKernel b r t x).map fun (y : ℝ≥0) (_ : Fin 1) => (y : ℝ)) where
  isProbabilityMeasure t _ := by
    have := isProbabilityMeasure_transitionKernel hb r t x
    exact (Measure.isProbabilityMeasure_map_iff measurable_coe_fin_one.aemeasurable).2 this
  ae_nonneg t _ := by
    have hm : MeasurableSet {y : Fin 1 → ℝ | ∀ i, 0 ≤ y i} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
    rw [ae_map_iff measurable_coe_fin_one.aemeasurable hm]
    exact ae_of_all _ fun y _ => NNReal.coe_nonneg y
  initial := by
    simp [transitionKernel, Measure.map_dirac' measurable_coe_fin_one]
  hasDerivWithinAt φ hφ t ht := by
    have hu : 0 < φ 0 := hφ 0
    have hD := one_add_mul_growth_pos hb.le r ht hu.le
    have hc : Continuous (laplaceTest φ) := by
      unfold laplaceTest
      simp only [dotProduct]
      fun_prop
    have hcont : Continuous (generator b r 0 (laplaceTest φ)) := by
      rw [funext (generator_laplaceTest b r 0 φ)]
      simp only [laplaceTest, dotProduct]
      fun_prop
    have hlap : ∀ s, 0 ≤ s → ∫ y, laplaceTest φ y ∂((transitionKernel b r s x).map
        fun (y : ℝ≥0) (_ : Fin 1) => (y : ℝ)) = Real.exp (-(x * laplaceExponent b r s (φ 0))) := by
      intro s hs
      rw [integral_map measurable_coe_fin_one.aemeasurable hc.aestronglyMeasurable]
      simp only [laplaceTest, dotProduct, Fin.sum_univ_one]
      exact integral_exp_neg_mul_transitionKernel hb hs x hu.le
    have hgen : ∫ y, generator b r 0 (laplaceTest φ) y ∂((transitionKernel b r t x).map
        fun (y : ℝ≥0) (_ : Fin 1) => (y : ℝ)) = (b * φ 0 ^ 2 - r * φ 0) *
          ∫ y, (y : ℝ) * Real.exp (-(φ 0 * y)) ∂(transitionKernel b r t x) := by
      rw [integral_map measurable_coe_fin_one.aemeasurable hcont.aestronglyMeasurable,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [generator_laplaceTest]
      simp only [laplaceTest, branchingMechanism, dotProduct, Fin.sum_univ_one, mulVec,
        Matrix.zero_apply, zero_mul, sub_zero]
      ring
    rw [hgen, integral_mul_exp_neg_mul_transitionKernel hb ht x hu]
    have hderiv := (((hasDerivAt_laplaceExponent_left b r t (φ 0) hD.ne').const_mul
      (x : ℝ)).neg).exp
    simp only [Pi.neg_apply] at hderiv
    refine (hderiv.hasDerivWithinAt.congr (fun s hs => hlap s hs) (hlap t ht)).congr_deriv ?_
    field_simp
    ring

end Feller

end MathlibExt.Probability.MultitypeFellerDiffusion
