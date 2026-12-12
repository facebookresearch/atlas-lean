/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.PoissonRandomField
public import MathlibExt.Analysis.Calculus.HigherPartials
public import MathlibExt.MeasureTheory.Measure.PiMarginalWithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Fin.Tuple

/-!
# Multi-population diffusion for the joint allele-frequency density

Gutenkunst, Hernandez, Williamson and Bustamante (2009, Methods, "Diffusion approximation")
consider `P` populations under Wright–Fisher reproduction and infinitely-many-sites mutation,
and the density `φ(x, τ)` of derived mutations at relative frequencies
`x = (x_1, …, x_P) ∈ [0, 1]^P`, `x_i` in population `i`, at time `τ`. Time is
`τ = t / (2 N_ref)` for `t` generations and a reference effective size `N_ref`; population `i`
has relative effective size `ν_i = N_i / N_ref` and scaled selection coefficient
`γ_i = 2 N_ref s_i`, and `M_{i←j} = 2 N_ref m_{i←j}` is the scaled rate of conservative
migration, `m_{i←j}` being the fraction of chromosomes of population `i` that are new migrants
from population `j` in each generation. In the diffusion approximation (large `N`, with
migration rates and selection coefficients of order `1 / N`) they take `φ` to evolve by their
Equation 1,

  `∂φ/∂τ = ½ ∑_i ∂²/∂x_i² [x_i (1 - x_i) / ν_i · φ]`
  `       - ∑_i ∂/∂x_i [(γ_i x_i (1 - x_i) + ∑_j M_{i←j} (x_j - x_i)) φ]`,

with no-flux boundary conditions except at the two corners where all frequencies are `0` (loss)
or all are `1` (fixation), and with new mutations injected at low frequency at a rate
proportional to the mutation flux `θ`. Population splits, admixture and the removal of a
population change the number of coordinates of `φ`: their Equation 2 gives the admixture of a
new population from populations `i` and `j`, in proportions `f` and `1 - f`, with a Dirac delta,
and a population is removed by integrating `φ` over its frequency.

Populations are indexed by `Fin P`, so the new population of a split or an admixture is the
last coordinate of `Fin (P + 1)`.

## Main definitions

* `forwardOperator`: the right-hand side of Equation 1.
* `SolvesDiffusionEquation`: the classical solutions of Equation 1 on the open cube `(0, 1)^P`,
  with parameters that may depend on time; the boundary conditions and the mutation source are
  not part of it.
* `admix`, `splitPopulation`, `removePopulation`: the demographic events, as maps of measures on
  frequency vectors, a measure with density `φ` standing for the density `φ`.

## Main results

* `forwardOperator_linearCombination`, `SolvesDiffusionEquation.linearCombination`: the
  equation is linear.
* `forwardOperator_fin_one`: for one population the migration term vanishes, and the operator
  is the one-population forward operator `½ (x (1 - x) φ / ν)'' - (γ x (1 - x) φ)'`.
* `stationary_iff_eq_prfDensity`: for one population, constant parameters and `ν ≠ 0`, the
  densities that are constant in time, solve the equation and have weighted density
  `x (1 - x) φ(x)` tending to `c` at `0` and to `0` at `1` are exactly those equal on `(0, 1)`
  to the Sawyer–Hartl Poisson-random-field density with `θ = c` and scaled selection
  coefficient `σ = ν γ`.
* `lintegral_admix_withDensity`: the Dirac-delta form of Equation 2.
* `admix_one`: a split is the admixture with `f = 1`.
* `removePopulation_restrict_withDensity`: removing population `k` from a measure with density
  on `[0, 1]^{P+1}` integrates the density over `x_k ∈ [0, 1]`.
* `removePopulation_last_admix`: removing the admixed population gives back the measure before
  the admixture.

## References

* R. N. Gutenkunst, R. D. Hernandez, S. H. Williamson and C. D. Bustamante, *Inferring the joint
  demographic history of multiple populations from multidimensional SNP frequency data*,
  PLoS Genet. 5 (2009), e1000695.
* S. A. Sawyer and D. L. Hartl, *Population genetics of polymorphism and divergence*,
  Genetics 132 (1992) 1161–1176.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Domains.Biology.PopulationGenetics.Diffusion.MultiPopulation

open MathlibExt.Biology.PopulationGenetics.Diffusion
open MetaMathlibExt (partialDeriv)

variable {P : ℕ}

/-! ### The forward operator and the diffusion equation -/

/-- **Forward operator of the multi-population diffusion** (Gutenkunst, Hernandez, Williamson and
Bustamante 2009, Equation 1). For `P` populations with relative effective sizes `ν i`, scaled
selection coefficients `γ i` and scaled migration rates `M i j = M_{i←j}` (into population `i`
from population `j`), and a density `φ` on frequency vectors `x : Fin P → ℝ`, it is
`½ ∑_i ∂²/∂x_i² [x_i (1 - x_i) / ν_i · φ](x) - ∑_i ∂/∂x_i [(γ_i x_i (1 - x_i)`
`+ ∑_j M_{i←j} (x_j - x_i)) φ](x)`, with the coordinate partial derivatives
`MetaMathlibExt.partialDeriv`; in the source's words, the first sum models genetic drift and the
second selection and migration. The model has `ν i > 0` and `M i j ≥ 0`. Lean's `a / 0 = 0`
gives the drift coefficient `0` when `ν i = 0`, and a partial derivative is `0` where the
function is not differentiable along its axis. -/
noncomputable def forwardOperator (ν γ : Fin P → ℝ) (M : Fin P → Fin P → ℝ)
    (φ : (Fin P → ℝ) → ℝ) (x : Fin P → ℝ) : ℝ :=
  (1 / 2) * ∑ i, partialDeriv (partialDeriv (fun y => y i * (1 - y i) / ν i * φ y) i) i x -
    ∑ i, partialDeriv (fun y => (γ i * y i * (1 - y i) + ∑ j, M i j * (y j - y i)) * φ y) i x

/-- **Classical solutions of the multi-population diffusion equation** (Gutenkunst, Hernandez,
Williamson and Bustamante 2009, Equation 1) on the open cube `(0, 1)^P`. Let the relative
effective sizes `ν τ`, the scaled selection coefficients `γ τ` and the scaled migration rates
`M τ` depend on the time `τ`, and let `I` be a set of times. A family `φ τ` of densities on
frequency vectors solves the equation at the times of `I` when, for every `τ ∈ I`, `φ τ` is
twice continuously differentiable on `(0, 1)^P` and, at every `x ∈ (0, 1)^P`, the function
`s ↦ φ s x` has derivative `forwardOperator (ν τ) (γ τ) (M τ) (φ τ) x` at `τ`. The source
completes the equation with no-flux boundary conditions except at the two corners where all
frequencies are `0` or all are `1`, and with new mutations injected at low frequency; neither is
part of this predicate. -/
def SolvesDiffusionEquation (ν γ : ℝ → Fin P → ℝ) (M : ℝ → Fin P → Fin P → ℝ) (I : Set ℝ)
    (φ : ℝ → (Fin P → ℝ) → ℝ) : Prop :=
  ∀ τ ∈ I, ContDiffOn ℝ 2 (φ τ) (univ.pi fun _ => Ioo 0 1) ∧
    ∀ x ∈ univ.pi (fun _ => Ioo (0 : ℝ) 1),
      HasDerivAt (fun s => φ s x) (forwardOperator (ν τ) (γ τ) (M τ) (φ τ) x) τ

private theorem add_smul_single_eq_update (x : Fin P → ℝ) (i : Fin P) (t : ℝ) :
    x + t • Pi.single i (1 : ℝ) = Function.update x i (x i + t) := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

private theorem partialDeriv_eq_deriv_update (g : (Fin P → ℝ) → ℝ) (i : Fin P)
    (x : Fin P → ℝ) :
    partialDeriv g i x = deriv (fun s => g (Function.update x i s)) (x i) := by
  simp only [partialDeriv, add_smul_single_eq_update]
  exact (deriv_comp_const_add (fun s => g (Function.update x i s)) (x i) 0).trans
    (by rw [add_zero])

private theorem partialDeriv_partialDeriv_eq_deriv_update (g : (Fin P → ℝ) → ℝ) (i : Fin P)
    (x : Fin P → ℝ) :
    partialDeriv (partialDeriv g i) i x =
      deriv (deriv fun s => g (Function.update x i s)) (x i) := by
  rw [partialDeriv_eq_deriv_update]
  congr 1
  funext s
  rw [partialDeriv_eq_deriv_update]
  simp only [Function.update_idem, Function.update_self]

-- The forward operator through one-variable derivatives: the partial derivatives along the axis
-- `i` at `x` are derivatives of `s ↦ · (Function.update x i s)` at `s = x i`.
theorem forwardOperator_eq_deriv_update (ν γ : Fin P → ℝ) (M : Fin P → Fin P → ℝ)
    (φ : (Fin P → ℝ) → ℝ) (x : Fin P → ℝ) :
    forwardOperator ν γ M φ x =
      (1 / 2) * ∑ i, deriv (deriv fun s => s * (1 - s) / ν i * φ (Function.update x i s)) (x i) -
        ∑ i, deriv (fun s => (γ i * s * (1 - s) +
          ∑ j, M i j * (Function.update x i s j - s)) * φ (Function.update x i s)) (x i) := by
  simp only [forwardOperator, partialDeriv_partialDeriv_eq_deriv_update]
  simp only [partialDeriv_eq_deriv_update, Function.update_self]

-- For one population the migration term `M 0 0 * (x 0 - x 0)` vanishes, and the operator is the
-- one-population forward operator `½ (s (1 - s) φ / ν)'' - (γ s (1 - s) φ)'` at `s = x 0`.
theorem forwardOperator_fin_one (ν γ : Fin 1 → ℝ) (M : Fin 1 → Fin 1 → ℝ)
    (φ : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) :
    forwardOperator ν γ M φ x =
      deriv (deriv fun s => s * (1 - s) / ν 0 * φ (fun _ => s)) (x 0) / 2 -
        deriv (fun s => γ 0 * s * (1 - s) * φ (fun _ => s)) (x 0) := by
  have hu : ∀ s : ℝ, Function.update x 0 s = fun _ => s := by
    intro s
    funext j
    fin_cases j
    simp
  rw [forwardOperator_eq_deriv_update]
  simp only [Fin.sum_univ_one, hu, sub_self, mul_zero, add_zero]
  ring

-- The forward operator at `x` depends only on the density near `x`.
theorem forwardOperator_congr (ν γ : Fin P → ℝ) (M : Fin P → Fin P → ℝ)
    {φ ψ : (Fin P → ℝ) → ℝ} {x : Fin P → ℝ} (h : φ =ᶠ[𝓝 x] ψ) :
    forwardOperator ν γ M φ x = forwardOperator ν γ M ψ x := by
  have hu : ∀ i, (fun s => φ (Function.update x i s)) =ᶠ[𝓝 (x i)]
      fun s => ψ (Function.update x i s) := by
    intro i
    have hc : Tendsto (fun s : ℝ => Function.update x i s) (𝓝 (x i)) (𝓝 x) := by
      have hcont : Continuous fun s : ℝ => Function.update x i s :=
        continuous_const.update i continuous_id
      simpa using hcont.tendsto (x i)
    exact hc.eventually h
  rw [forwardOperator_eq_deriv_update, forwardOperator_eq_deriv_update]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Filter.EventuallyEq.deriv_eq (Filter.EventuallyEq.deriv ?_)
    filter_upwards [hu i] with s hs
    rw [hs]
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hu i] with s hs
    rw [hs]

private theorem deriv_linearCombination {f g : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (a b : ℝ) :
    deriv (fun s => a * f s + b * g s) t = a * deriv f t + b * deriv g t :=
  ((hf.hasDerivAt.const_mul a).add (hg.hasDerivAt.const_mul b)).deriv

private theorem deriv_deriv_linearCombination {f g : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t)
    (hg : ContDiffAt ℝ 2 g t) (a b : ℝ) :
    deriv (deriv fun s => a * f s + b * g s) t =
      a * deriv (deriv f) t + b * deriv (deriv g) t := by
  have hf1 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s :=
    (hf.eventually (by simp)).mono fun s hs => hs.differentiableAt (by norm_num)
  have hg1 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ g s :=
    (hg.eventually (by simp)).mono fun s hs => hs.differentiableAt (by norm_num)
  have hd : (deriv fun s => a * f s + b * g s) =ᶠ[𝓝 t]
      fun s => a * deriv f s + b * deriv g s := by
    filter_upwards [hf1, hg1] with s h1 h2
    exact deriv_linearCombination h1 h2 a b
  rw [hd.deriv_eq]
  exact deriv_linearCombination ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)) ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)) a b

private theorem contDiffAt_update {φ : (Fin P → ℝ) → ℝ} {x : Fin P → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (i : Fin P) {A : ℝ → ℝ} (hA : ContDiff ℝ 2 A) :
    ContDiffAt ℝ 2 (fun s => A s * φ (Function.update x i s)) (x i) := by
  refine hA.contDiffAt.mul ?_
  refine ContDiffAt.comp (x i) ?_ (contDiff_update 2 x i).contDiffAt
  simpa using hφ

-- **Linearity.** On densities twice continuously differentiable at `x`, the forward operator at
-- `x` is linear.
theorem forwardOperator_linearCombination (ν γ : Fin P → ℝ) (M : Fin P → Fin P → ℝ)
    {φ ψ : (Fin P → ℝ) → ℝ} {x : Fin P → ℝ} (hφ : ContDiffAt ℝ 2 φ x)
    (hψ : ContDiffAt ℝ 2 ψ x) (a b : ℝ) :
    forwardOperator ν γ M (fun y => a * φ y + b * ψ y) x =
      a * forwardOperator ν γ M φ x + b * forwardOperator ν γ M ψ x := by
  have hB : ∀ i, ContDiff ℝ 2 fun s : ℝ =>
      γ i * s * (1 - s) + ∑ j, M i j * (Function.update x i s j - s) := by
    intro i
    have hu : ∀ j, ContDiff ℝ 2 fun s : ℝ => Function.update x i s j := fun j =>
      (contDiff_apply ℝ (fun _ => ℝ) j).comp (contDiff_update 2 x i)
    refine ContDiff.add (by fun_prop) (ContDiff.sum fun j _ => ?_)
    exact contDiff_const.mul ((hu j).sub contDiff_id)
  have hA : ∀ i, ContDiff ℝ 2 fun s : ℝ => s * (1 - s) / ν i := fun i => by fun_prop
  simp only [forwardOperator_eq_deriv_update]
  have e1 : ∀ i, (fun s => s * (1 - s) / ν i *
      (a * φ (Function.update x i s) + b * ψ (Function.update x i s))) =
      fun s => a * (s * (1 - s) / ν i * φ (Function.update x i s)) +
        b * (s * (1 - s) / ν i * ψ (Function.update x i s)) := fun i => by
    funext s
    ring
  have e2 : ∀ i, (fun s => (γ i * s * (1 - s) + ∑ j, M i j * (Function.update x i s j - s)) *
      (a * φ (Function.update x i s) + b * ψ (Function.update x i s))) =
      fun s => a * ((γ i * s * (1 - s) + ∑ j, M i j * (Function.update x i s j - s)) *
          φ (Function.update x i s)) +
        b * ((γ i * s * (1 - s) + ∑ j, M i j * (Function.update x i s j - s)) *
          ψ (Function.update x i s)) := fun i => by
    funext s
    ring
  simp only [e1, e2]
  rw [Finset.sum_congr rfl fun i _ => deriv_deriv_linearCombination
      (contDiffAt_update hφ i (hA i)) (contDiffAt_update hψ i (hA i)) a b,
    Finset.sum_congr rfl fun i _ => deriv_linearCombination
      ((contDiffAt_update hφ i (hB i)).differentiableAt (by norm_num))
      ((contDiffAt_update hψ i (hB i)).differentiableAt (by norm_num)) a b]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

-- **Superposition.** Linear combinations of solutions on the same times, with the same
-- parameters, are solutions.
theorem SolvesDiffusionEquation.linearCombination {ν γ : ℝ → Fin P → ℝ}
    {M : ℝ → Fin P → Fin P → ℝ} {I : Set ℝ} {φ ψ : ℝ → (Fin P → ℝ) → ℝ}
    (hφ : SolvesDiffusionEquation ν γ M I φ) (hψ : SolvesDiffusionEquation ν γ M I ψ)
    (a b : ℝ) :
    SolvesDiffusionEquation ν γ M I fun τ y => a * φ τ y + b * ψ τ y := by
  have hopen : IsOpen (univ.pi fun _ : Fin P => Ioo (0 : ℝ) 1) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  intro τ hτ
  obtain ⟨hφ1, hφ2⟩ := hφ τ hτ
  obtain ⟨hψ1, hψ2⟩ := hψ τ hτ
  refine ⟨(contDiffOn_const.mul hφ1).add (contDiffOn_const.mul hψ1), fun x hx => ?_⟩
  rw [forwardOperator_linearCombination (ν τ) (γ τ) (M τ)
    (hφ1.contDiffAt (hopen.mem_nhds hx)) (hψ1.contDiffAt (hopen.mem_nhds hx)) a b]
  exact ((hφ2 x hx).const_mul a).add ((hψ2 x hx).const_mul b)

-- **Stationary solutions.** With parameters constant in time and a nonempty set of times, a
-- density constant in time solves the equation exactly when it is twice continuously
-- differentiable on the open cube and the forward operator vanishes there.
theorem solvesDiffusionEquation_const_iff {ν γ : Fin P → ℝ} {M : Fin P → Fin P → ℝ}
    {I : Set ℝ} (hI : I.Nonempty) {φ : (Fin P → ℝ) → ℝ} :
    SolvesDiffusionEquation (fun _ => ν) (fun _ => γ) (fun _ => M) I (fun _ => φ) ↔
      ContDiffOn ℝ 2 φ (univ.pi fun _ => Ioo 0 1) ∧
        ∀ x ∈ univ.pi (fun _ => Ioo (0 : ℝ) 1), forwardOperator ν γ M φ x = 0 := by
  constructor
  · intro h
    obtain ⟨τ, hτ⟩ := hI
    obtain ⟨h1, h2⟩ := h τ hτ
    exact ⟨h1, fun x hx => (h2 x hx).unique (hasDerivAt_const τ (φ x))⟩
  · rintro ⟨h1, h2⟩ τ _
    refine ⟨h1, fun x hx => ?_⟩
    rw [h2 x hx]
    exact hasDerivAt_const τ (φ x)

/-! ### One population: the stationary solution -/

private theorem contDiff_kimuraFixation (σ : ℝ) : ContDiff ℝ 2 (kimuraFixation σ) := by
  unfold kimuraFixation
  split_ifs
  · exact contDiff_id
  · fun_prop

private theorem contDiffOn_prfDensity (c σ : ℝ) :
    ContDiffOn ℝ 2 (prfDensity c σ) (Ioo 0 1) := by
  unfold prfDensity
  refine ContDiffOn.div ?_ ?_ ?_
  · exact (contDiff_const.mul ((contDiff_kimuraFixation σ).comp
      (contDiff_const.sub contDiff_id))).contDiffOn
  · fun_prop
  · intro x hx
    exact mul_ne_zero hx.1.ne' (sub_pos.2 hx.2).ne'

private theorem forwardOperator_prfDensity (ν γ : Fin 1 → ℝ) (hν : ν 0 ≠ 0)
    (M : Fin 1 → Fin 1 → ℝ) (c : ℝ) {x : Fin 1 → ℝ} (hx : x 0 ∈ Ioo (0 : ℝ) 1) :
    forwardOperator ν γ M (fun y => prfDensity c (ν 0 * γ 0) (y 0)) x = 0 := by
  rw [forwardOperator_fin_one]
  have h1 : (fun s : ℝ => s * (1 - s) / ν 0 * prfDensity c (ν 0 * γ 0) s) =
      fun s => s * (1 - s) * prfDensity c (ν 0 * γ 0) s / ν 0 := by
    funext s
    ring
  have h2 : (fun s : ℝ => γ 0 * s * (1 - s) * prfDensity c (ν 0 * γ 0) s) =
      fun s => γ 0 * (s * (1 - s) * prfDensity c (ν 0 * γ 0) s) := by
    funext s
    ring
  have h3 : (deriv fun s : ℝ => s * (1 - s) * prfDensity c (ν 0 * γ 0) s / ν 0) =
      fun s => deriv (fun s : ℝ => s * (1 - s) * prfDensity c (ν 0 * γ 0) s) s / ν 0 := by
    funext s
    exact deriv_div_const _
  simp only [h1, h2, h3, deriv_div_const, deriv_const_mul_field]
  have key := forward_prfDensity c (ν 0 * γ 0) hx
  rw [show deriv (deriv fun s => s * (1 - s) * prfDensity c (ν 0 * γ 0) s) (x 0) =
      2 * (ν 0 * γ 0 * deriv (fun s => s * (1 - s) * prfDensity c (ν 0 * γ 0) s) (x 0)) by
    linarith]
  field_simp
  ring

private theorem mem_pi_Ioo_fin_one {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (fun _ : Fin 1 => s) ∈ univ.pi fun _ : Fin 1 => Ioo (0 : ℝ) 1 :=
  mem_univ_pi.2 fun _ => hs

private theorem eq_const_fin_one (x : Fin 1 → ℝ) : x = fun _ => x 0 := by
  funext j
  fin_cases j
  rfl

/-- **Stationary solution for one population** (Sawyer and Hartl 1992). Let `P = 1`, with
relative effective size `ν` and scaled selection coefficient `γ` constant in time, `ν 0 ≠ 0`,
and any scaled migration rates `M` (the migration term vanishes for one population,
`forwardOperator_fin_one`). Let `I` be
a nonempty set of times, `c` a real number and `φ` a density on frequency vectors
`x : Fin 1 → ℝ`, written `φ(s)` at the vector with entry `s`. Then `φ`, taken constant in time,
solves the diffusion equation at the times of `I` (`SolvesDiffusionEquation`), with weighted
density `s (1 - s) φ(s)` tending to `c` as `s → 0⁺` and to `0` as `s → 1⁻`, if and only if `φ`
is the Sawyer–Hartl Poisson-random-field density `prfDensity c (ν 0 * γ 0)` on `(0, 1)`: the
one-population density with `θ = c` and scaled selection coefficient
`σ = ν γ = (N_1 / N_ref) (2 N_ref s_1) = 2 N_1 s_1`, that of the population in units of its own
size. -/
theorem stationary_iff_eq_prfDensity {ν γ : Fin 1 → ℝ} (hν : ν 0 ≠ 0)
    (M : Fin 1 → Fin 1 → ℝ) {I : Set ℝ} (hI : I.Nonempty) (c : ℝ)
    (φ : (Fin 1 → ℝ) → ℝ) :
    (SolvesDiffusionEquation (fun _ => ν) (fun _ => γ) (fun _ => M) I (fun _ => φ) ∧
        Tendsto (fun s => s * (1 - s) * φ (fun _ => s)) (𝓝[>] 0) (𝓝 c) ∧
        Tendsto (fun s => s * (1 - s) * φ (fun _ => s)) (𝓝[<] 1) (𝓝 0)) ↔
      ∀ x ∈ univ.pi (fun _ => Ioo (0 : ℝ) 1), φ x = prfDensity c (ν 0 * γ 0) (x 0) := by
  set σ := ν 0 * γ 0 with hσ
  have hopen : IsOpen (univ.pi fun _ : Fin 1 => Ioo (0 : ℝ) 1) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hemb : ContDiff ℝ 2 fun s : ℝ => (fun _ : Fin 1 => s) := contDiff_pi.2 fun _ => contDiff_id
  have hev : (∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1) ∧ ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (0 : ℝ) 1 :=
    ⟨Ioo_mem_nhdsGT zero_lt_one, Ioo_mem_nhdsLT zero_lt_one⟩
  rw [solvesDiffusionEquation_const_iff hI]
  constructor
  · rintro ⟨⟨hC2, hL⟩, h0, h1⟩
    set g : ℝ → ℝ := fun s => φ (fun _ => s) with hg
    have hgC : ContDiffOn ℝ 2 g (Ioo 0 1) :=
      hC2.comp hemb.contDiffOn fun s hs => mem_pi_Ioo_fin_one hs
    set G : ℝ → ℝ := fun s => s * (1 - s) * g s with hG
    have hGC : ContDiffOn ℝ 2 G (Ioo 0 1) :=
      ((by fun_prop : ContDiff ℝ 2 fun s : ℝ => s * (1 - s)).contDiffOn).mul hgC
    -- `G` extended to `[0, 1]` by its limits at the endpoints
    set F : ℝ → ℝ := fun s => if s = 0 then c else if s = 1 then 0 else G s with hF
    have hFG : ∀ s ∈ Ioo (0 : ℝ) 1, F s = G s := fun s hs => by
      simp [hF, hs.1.ne', hs.2.ne]
    have hFGev : ∀ s ∈ Ioo (0 : ℝ) 1, F =ᶠ[𝓝 s] G := fun s hs =>
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hFG
    have hGd : ∀ s ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ G s := fun s hs =>
      (hGC.differentiableOn (by norm_num) s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
    have hGd' : ∀ s ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv G) s := fun s hs =>
      ((hGC.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).differentiableOn (by norm_num) s
        hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
    have key := eq_prfDensity_of_forward (θ := c) (σ := σ) (φ := g) (F := F)
      (fun s hs => hFG s hs)
      (by
        intro s hs
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · rw [continuousWithinAt_Icc_iff_Ici zero_lt_one, ← continuousWithinAt_Ioi_iff_Ici,
            ContinuousWithinAt]
          have : F 0 = c := by simp [hF]
          rw [this]
          exact h0.congr' (hev.1.mono fun s hs => (hFG s hs).symm)
        rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · rw [continuousWithinAt_Icc_iff_Iic zero_lt_one, ← continuousWithinAt_Iio_iff_Iic,
            ContinuousWithinAt]
          have : F 1 = 0 := by simp [hF]
          rw [this]
          exact h1.congr' (hev.2.mono fun s hs => (hFG s hs).symm)
        exact ((hGd s ⟨hs0, hs1⟩).continuousAt.congr
          (hFGev s ⟨hs0, hs1⟩).symm).continuousWithinAt)
      (fun s hs => ((hGd s hs).congr_of_eventuallyEq (hFGev s hs)).differentiableWithinAt)
      (fun s hs => ((hGd' s hs).congr_of_eventuallyEq
        (hFGev s hs).deriv).differentiableWithinAt)
      (by
        intro s hs
        have hLs := hL _ (mem_pi_Ioo_fin_one hs)
        rw [forwardOperator_fin_one] at hLs
        have e1 : (fun t : ℝ => t * (1 - t) / ν 0 * φ (fun _ => t)) = fun t => G t / ν 0 := by
          funext t
          simp only [hG, hg]
          ring
        have e2 : (fun t : ℝ => γ 0 * t * (1 - t) * φ (fun _ => t)) = fun t => γ 0 * G t := by
          funext t
          simp only [hG, hg]
          ring
        have e3 : (deriv fun t => G t / ν 0) = fun t => deriv G t / ν 0 := by
          funext t
          exact deriv_div_const _
        simp only [e1, e2, e3, deriv_div_const, deriv_const_mul_field] at hLs
        rw [(hFGev s hs).deriv_eq, (hFGev s hs).deriv.deriv_eq]
        field_simp at hLs
        linear_combination hLs / 2)
      (by simp [hF]) (by simp [hF])
    intro x hx
    rw [eq_const_fin_one x] at hx ⊢
    exact key (x 0) (mem_univ_pi.1 hx 0)
  · intro h
    have hloc : ∀ x ∈ univ.pi (fun _ => Ioo (0 : ℝ) 1),
        φ =ᶠ[𝓝 x] fun y => prfDensity c σ (y 0) := fun x hx =>
      Filter.eventually_of_mem (hopen.mem_nhds hx) h
    refine ⟨⟨?_, fun x hx => ?_⟩, ?_, ?_⟩
    · exact ((contDiffOn_prfDensity c σ).comp
        (by fun_prop : ContDiff ℝ 2 fun y : Fin 1 → ℝ => y 0).contDiffOn
        fun y hy => mem_univ_pi.1 hy 0).congr h
    · rw [forwardOperator_congr ν γ M (hloc x hx)]
      exact forwardOperator_prfDensity ν γ hν M c (mem_univ_pi.1 hx 0)
    · refine (tendsto_weighted_prfDensity_zero c σ).congr' ?_
      filter_upwards [hev.1] with s hs
      rw [h _ (mem_pi_Ioo_fin_one hs)]
    · refine (tendsto_weighted_prfDensity_one c σ).congr' ?_
      filter_upwards [hev.2] with s hs
      rw [h _ (mem_pi_Ioo_fin_one hs)]

/-! ### Demographic events -/

/-- **Admixture** (Gutenkunst, Hernandez, Williamson and Bustamante 2009, Equation 2). A new
population `P + 1` formed from populations `i` and `j` in proportions `f` and `1 - f`
(`0 ≤ f ≤ 1` in the model) has frequency `f x_i + (1 - f) x_j`. On a measure `μ` of derived
mutations over the frequency vectors of `P` populations, admixture is the image of `μ` under
`x ↦ (x, f x_i + (1 - f) x_j)`, the new population being the last coordinate. When `μ` has
density `φ`, this is the measure that Equation 2 writes `φ(x) δ(x_{P+1} - [f x_i + (1 - f) x_j])`
(`lintegral_admix_withDensity`). For `0 ≤ f ≤ 1` it carries a measure on `[0, 1]^P` to a measure
on `[0, 1]^{P+1}` (`admix_compl_Icc`). -/
noncomputable def admix (i j : Fin P) (f : ℝ) (μ : Measure (Fin P → ℝ)) :
    Measure (Fin (P + 1) → ℝ) :=
  μ.map fun x => Fin.snoc x (f * x i + (1 - f) * x j)

/-- **Population split.** A new population `P + 1` split from population `i` starts with the
frequencies of population `i`: on a measure `μ` over the frequency vectors of `P` populations,
the split is the image of `μ` under `x ↦ (x, x_i)`, the new population being the last
coordinate. It is the admixture with `f = 1` (`admix_one`). -/
noncomputable def splitPopulation (i : Fin P) (μ : Measure (Fin P → ℝ)) :
    Measure (Fin (P + 1) → ℝ) :=
  μ.map fun x => Fin.snoc x (x i)

/-- **Removal of a population.** Dropping population `k` maps a measure `μ` over the frequency
vectors of `P + 1` populations to its image under deleting the `k`-th coordinate
(`Fin.removeNth k`): the marginal of `μ` on the other `P` populations. For a measure with
density on `[0, 1]^{P+1}` it integrates the density over the frequency of population `k`
(`removePopulation_restrict_withDensity`). -/
noncomputable def removePopulation (k : Fin (P + 1)) (μ : Measure (Fin (P + 1) → ℝ)) :
    Measure (Fin P → ℝ) :=
  μ.map (Fin.removeNth k)

-- The map `x ↦ (x, f x_i + (1 - f) x_j)` of `admix` is measurable.
theorem measurable_admix_snoc (i j : Fin P) (f : ℝ) :
    Measurable fun x : Fin P → ℝ => (Fin.snoc x (f * x i + (1 - f) * x j) : Fin (P + 1) → ℝ) :=
  (continuous_id.finSnoc (by fun_prop)).measurable

-- Integrals against the admixed measure.
theorem lintegral_admix (i j : Fin P) (f : ℝ) (μ : Measure (Fin P → ℝ))
    {g : (Fin (P + 1) → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂admix i j f μ = ∫⁻ x, g (Fin.snoc x (f * x i + (1 - f) * x j)) ∂μ :=
  lintegral_map hg (measurable_admix_snoc i j f)

/-- **The Dirac-delta form of admixture** (Gutenkunst, Hernandez, Williamson and Bustamante
2009, Equation 2). Let `ν` be a measure on the frequency vectors of `P` populations, `ρ` a
measurable density with respect to `ν`, `i` and `j` populations, `f` a real number and `g` a
measurable function from the frequency vectors of `P + 1` populations to `[0, ∞]`. Then
`∫ g d(admix i j f (ρ ν)) = ∫ ρ(x) g(x, f x_i + (1 - f) x_j) dν(x)`: the admixed measure acts
on `g` as `ρ(x) δ(x_{P+1} - [f x_i + (1 - f) x_j])` does. -/
theorem lintegral_admix_withDensity (i j : Fin P) (f : ℝ) (ν : Measure (Fin P → ℝ))
    {ρ : (Fin P → ℝ) → ℝ≥0∞} (hρ : Measurable ρ) {g : (Fin (P + 1) → ℝ) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z, g z ∂admix i j f (ν.withDensity ρ) =
      ∫⁻ x, ρ x * g (Fin.snoc x (f * x i + (1 - f) * x j)) ∂ν := by
  rw [lintegral_admix i j f _ hg]
  exact lintegral_withDensity_eq_lintegral_mul ν hρ (hg.comp (measurable_admix_snoc i j f))

/-- **A split is admixture with `f = 1`.** For populations `i` and `j` and a measure `μ` on the
frequency vectors of `P` populations, `admix i j 1 μ = splitPopulation i μ`: the new population
has frequency `x_{P+1} = x_i`, whatever `j` is. -/
theorem admix_one (i j : Fin P) (μ : Measure (Fin P → ℝ)) :
    admix i j 1 μ = splitPopulation i μ := by
  simp [admix, splitPopulation]

-- With `f = 0` the new population is a copy of population `j`.
theorem admix_zero (i j : Fin P) (μ : Measure (Fin P → ℝ)) :
    admix i j 0 μ = splitPopulation j μ := by
  simp [admix, splitPopulation]

-- Admixing a population with itself is a split, for every `f`.
theorem admix_self (i : Fin P) (f : ℝ) (μ : Measure (Fin P → ℝ)) :
    admix i i f μ = splitPopulation i μ := by
  simp only [admix, splitPopulation]
  congr
  funext x
  congr 1
  ring

-- Admixture keeps the total mass (the number of sites).
theorem admix_apply_univ (i j : Fin P) (f : ℝ) (μ : Measure (Fin P → ℝ)) :
    admix i j f μ univ = μ univ := by
  rw [admix, Measure.map_apply (measurable_admix_snoc i j f) MeasurableSet.univ, preimage_univ]

-- For `0 ≤ f ≤ 1`, admixture carries a measure on `[0, 1]^P` to a measure on `[0, 1]^{P+1}`.
theorem admix_compl_Icc {i j : Fin P} {f : ℝ} (hf : f ∈ Icc (0 : ℝ) 1)
    {μ : Measure (Fin P → ℝ)} (hμ : μ (Icc 0 1)ᶜ = 0) :
    admix i j f μ (Icc 0 1)ᶜ = 0 := by
  rw [admix, Measure.map_apply (measurable_admix_snoc i j f) measurableSet_Icc.compl]
  refine measure_mono_null ?_ hμ
  intro x hx hxc
  refine hx ⟨fun k => ?_, fun k => ?_⟩ <;> refine Fin.lastCases ?_ (fun k => ?_) k
  · have h1 := hxc.1 i
    have h2 := hxc.1 j
    simp only [Pi.zero_apply] at h1 h2
    simp only [Fin.snoc_last, Pi.zero_apply]
    nlinarith [hf.1, hf.2]
  · simpa using hxc.1 k
  · have h1 := hxc.2 i
    have h2 := hxc.2 j
    simp only [Pi.one_apply] at h1 h2
    simp only [Fin.snoc_last, Pi.one_apply]
    nlinarith [hf.1, hf.2]
  · simpa using hxc.2 k

-- Removing the admixed population gives back the measure before the admixture.
theorem removePopulation_last_admix (i j : Fin P) (f : ℝ) (μ : Measure (Fin P → ℝ)) :
    removePopulation (Fin.last P) (admix i j f μ) = μ := by
  have hrem : Measurable (Fin.removeNth (Fin.last P) : (Fin (P + 1) → ℝ) → Fin P → ℝ) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  rw [removePopulation, admix, Measure.map_map hrem (measurable_admix_snoc i j f)]
  simp [Function.comp_def, Fin.removeNth_last, Fin.init_snoc]

-- Removing the population split off gives back the measure before the split.
theorem removePopulation_last_splitPopulation (i : Fin P) (μ : Measure (Fin P → ℝ)) :
    removePopulation (Fin.last P) (splitPopulation i μ) = μ := by
  rw [← admix_one i i μ, removePopulation_last_admix]

/-- **Removal integrates the density over the removed frequency** (Gutenkunst, Hernandez,
Williamson and Bustamante 2009, Methods). Let `k` be one of `P + 1` populations and `ρ` a
measurable function from frequency vectors to `[0, ∞]`, the density with respect to Lebesgue
measure on the cube `[0, 1]^{P+1}`. Removing population `k` gives the measure on `[0, 1]^P` with
density `y ↦ ∫_{[0, 1]} ρ(Fin.insertNth k t y) dt`, the density integrated over the frequency
`x_k = t` of population `k`. -/
theorem removePopulation_restrict_withDensity (k : Fin (P + 1))
    {ρ : (Fin (P + 1) → ℝ) → ℝ≥0∞} (hρ : Measurable ρ) :
    removePopulation k ((volume.restrict (Icc 0 1)).withDensity ρ) =
      (volume.restrict (Icc 0 1)).withDensity
        fun y => ∫⁻ t in Icc 0 1, ρ (Fin.insertNth k t y) := by
  rw [removePopulation, ← withDensity_indicator measurableSet_Icc, volume_pi,
    Measure.map_removeNth_withDensity _ k (hρ.indicator measurableSet_Icc),
    ← withDensity_indicator measurableSet_Icc, ← volume_pi]
  congr 1
  funext y
  by_cases hy : y ∈ Icc (0 : Fin P → ℝ) 1
  · rw [indicator_of_mem hy, ← lintegral_indicator measurableSet_Icc]
    congr 1
    funext t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem ht, indicator_of_mem (Fin.insertNth_mem_Icc.2 ⟨ht, hy⟩)]
    · rw [indicator_of_notMem ht,
        indicator_of_notMem fun h => ht (Fin.insertNth_mem_Icc.1 h).1]
  · rw [indicator_of_notMem hy]
    have h0 : ∀ t, (Icc 0 1).indicator ρ (Fin.insertNth k t y) = 0 := fun t =>
      indicator_of_notMem (fun h => hy (Fin.insertNth_mem_Icc.1 h).2) _
    simp [h0]

end Domains.Biology.PopulationGenetics.Diffusion.MultiPopulation
