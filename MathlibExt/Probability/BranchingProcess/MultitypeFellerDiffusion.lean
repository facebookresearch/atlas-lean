/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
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
(their Eq. (5)) from the backward equation `d/dt E[f(X(t))] = E[(𝓛 f)(X(t))]` (their Eq. (4)),
applied to the exponentials `f(x) = e^{-φ·x}` with `φᵢ > 0` (`laplaceTest`).
`SolvesBackwardEquation b r γ x₀ μ` asks this of a family `μ` of probability measures on `ℝ_+^d`
started at `δ_{x₀}`. On these exponentials the generator acts through the branching mechanism `ψ`
(`branchingMechanism`): `𝓛 e^{-φ·x} = (x · ψ(φ)) e^{-φ·x}` with
`ψⱼ(φ) = b φⱼ² - r φⱼ - ∑ᵢ γⱼᵢ φᵢ` (`generator_laplaceTest`). For one type and `γ = 0`, the laws of
Feller's branching diffusion with the same `b` and `r` solve the backward equation
(`solvesBackwardEquation_transitionKernel`).

The population is extinct when its total mass `∑ᵢ Xᵢ(t)` is `0`; `survivalLaplace ν φ` is the
Laplace transform at `φ` of a measure `ν` conditioned on a positive total mass.

## Main definitions

* `generator b r γ f x`: the generator `𝓛`, with partial derivatives along the coordinate axes.
* `laplaceTest φ x`: the exponential test function `e^{-φ·x}`.
* `branchingMechanism b r γ φ`: the vector `ψ(φ)`.
* `SolvesBackwardEquation b r γ x₀ μ`: `μ` solves the backward equation on the exponentials,
  started at `x₀`.
* `survivalLaplace ν φ`: the Laplace transform of `ν` conditioned on a positive total mass.

## Main results

* `generator_laplaceTest`: `𝓛 e^{-φ·x} = (x · ψ(φ)) e^{-φ·x}` at every `x ∈ ℝ^d`.
* `solvesBackwardEquation_transitionKernel`: for one type and `γ = 0`, the laws of Feller's
  branching diffusion solve the backward equation.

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
`r = α`. The partial derivatives are those of `s ↦ f(x₁, …, xᵢ₋₁, s, xᵢ₊₁, …, x_d)` at `s = xᵢ`,
taken with `deriv`, which is `0` where a derivative does not exist (applied twice for
`∂²f/∂xᵢ²`). The intended arguments are `x ∈ ℝ_+^d`, twice differentiable `f`, `b > 0`, real `r`
and a rate matrix `γ` (`ProbabilityTheory.IsRateMatrix`); the definition accepts any `f`, `x`, `b`,
`r` and `γ`. -/
noncomputable def generator (b r : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  b * ∑ i, x i * deriv (deriv fun s => f (Function.update x i s)) (x i) +
    r * ∑ i, x i * deriv (fun s => f (Function.update x i s)) (x i) +
    ∑ i, ∑ j, γ j i * x j * deriv (fun s => f (Function.update x i s)) (x i)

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

-- Moving the `i`-th coordinate of `x` to `s` changes `φ·x` by `φᵢ (s - xᵢ)`.
private theorem dotProduct_update (φ x : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    φ ⬝ᵥ Function.update x i s = φ ⬝ᵥ x + φ i * (s - x i) := by
  have h : Function.update x i s = x + Pi.single i (s - x i) := by
    ext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
  rw [h, dotProduct_add, dotProduct_single]

-- The partial derivative of `e^{-φ·x}` along the `i`-th axis, at every point of the axis.
theorem hasDerivAt_laplaceTest_update (φ x : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    HasDerivAt (fun s => laplaceTest φ (Function.update x i s))
      (-φ i * laplaceTest φ (Function.update x i s)) s := by
  have hdot : HasDerivAt (fun s => φ ⬝ᵥ Function.update x i s) (φ i) s := by
    simp only [dotProduct_update]
    simpa using (((hasDerivAt_id s).sub_const (x i)).const_mul (φ i)).const_add (φ ⬝ᵥ x)
  have h := hdot.neg.exp
  simp only [Pi.neg_apply] at h
  unfold laplaceTest
  convert h using 1
  ring

-- The first partial derivative of `e^{-φ·x}` along the `i`-th axis.
theorem deriv_laplaceTest_update (φ x : Fin d → ℝ) (i : Fin d) :
    deriv (fun s => laplaceTest φ (Function.update x i s)) =
      fun s => -φ i * laplaceTest φ (Function.update x i s) :=
  funext fun s => (hasDerivAt_laplaceTest_update φ x i s).deriv

-- The second partial derivative of `e^{-φ·x}` along the `i`-th axis.
theorem deriv_deriv_laplaceTest_update (φ x : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    deriv (deriv fun s => laplaceTest φ (Function.update x i s)) s =
      φ i ^ 2 * laplaceTest φ (Function.update x i s) := by
  rw [deriv_laplaceTest_update]
  rw [((hasDerivAt_laplaceTest_update φ x i s).const_mul (-φ i)).deriv]
  ring

/-- **The generator on exponentials**: for every real `b`, `r`, matrix `γ` and vectors `φ`, `x`,
`(𝓛 e^{-φ·y})(x) = (x · ψ(φ)) e^{-φ·x}`, where `𝓛 = generator b r γ` and
`ψ = branchingMechanism b r γ`. -/
theorem generator_laplaceTest (b r : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (φ x : Fin d → ℝ) :
    generator b r γ (laplaceTest φ) x = (x ⬝ᵥ branchingMechanism b r γ φ) * laplaceTest φ x := by
  simp only [generator, deriv_deriv_laplaceTest_update]
  simp only [deriv_laplaceTest_update, Function.update_eq_self, branchingMechanism, dotProduct,
    mulVec]
  rw [Finset.sum_comm (f := fun i j => γ j i * x j * (-φ i * laplaceTest φ x))]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  rw [sub_eq_add_neg _ (∑ i, _), ← Finset.sum_neg_distrib]
  ring_nf

/-- A family `μ` of measures on `ℝ^d` **solves the backward equation** of the neutral multitype
Feller diffusion with diffusion coefficient `b`, growth rate `r` and type-change rate matrix `γ`,
started at `x₀`, when

* `μ t` is a probability measure carried by `ℝ_+^d`, for every `t ≥ 0`;
* `μ 0` is the point mass at `x₀`;
* for every `φ` with `φᵢ > 0` for all `i` and every `t ≥ 0`, the Laplace transform
  `s ↦ ∫ e^{-φ·x} dμ_s(x)` has derivative `∫ (𝓛 e^{-φ·y})(x) dμ_t(x)` at `t` within `[0, ∞)`,
  where `𝓛` is `generator b r γ`.

The last condition is the backward equation `d/dt E[f(X(t))] = E[(𝓛 f)(X(t))]` that Burden and
Griffiths (2023, Eq. (4), numbered as in arXiv:2107.13197v3) state for the laws of the diffusion
with `b = 1/2` and `r = α`, on the test functions `f(x) = e^{-φ·x}` of its Laplace transform (their
Eq. (5)). Nothing is asked of `μ t` for `t < 0`. The intended parameters are `b > 0`, real `r`, a
rate matrix `γ` (`ProbabilityTheory.IsRateMatrix`) and `x₀ ∈ ℝ_+^d`; the structure accepts any real
`b`, `r`, matrix `γ` and point `x₀`. -/
structure SolvesBackwardEquation (b r : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (μ : ℝ → Measure (Fin d → ℝ)) : Prop where
  /-- `μ t` is a probability measure for every `t ≥ 0`. -/
  isProbabilityMeasure (t : ℝ) (ht : 0 ≤ t) : IsProbabilityMeasure (μ t)
  /-- `μ t` is carried by `ℝ_+^d` for every `t ≥ 0`. -/
  ae_nonneg (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ x ∂μ t, ∀ i, 0 ≤ x i
  /-- The family starts at `x₀`. -/
  initial : μ 0 = Measure.dirac x₀
  /-- The backward equation for the exponential test functions `e^{-φ·x}`, `φᵢ > 0`. -/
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

/-- **Feller's branching diffusion solves the one-type backward equation.** For `b > 0`, every `r`
and `x ≥ 0`, the laws `κ_t(x)` of Feller's branching diffusion with diffusion coefficient `b` and
growth rate `r` (`FellerBranchingDiffusion.transitionKernel`), read on `ℝ^1`, solve the backward
equation of the neutral multitype Feller diffusion with one type, the same `b` and `r`, and the
type-change rate matrix `0`, started at `x`. -/
theorem solvesBackwardEquation_transitionKernel {b : ℝ} (hb : 0 < b) (r : ℝ) (x : ℝ≥0) :
    SolvesBackwardEquation b r (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => (x : ℝ))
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
