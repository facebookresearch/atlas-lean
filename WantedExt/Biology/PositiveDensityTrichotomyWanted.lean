/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticMatrixModel
public import MathlibExt.Analysis.Matrix.Conorm
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Bases

/-!
# Dynamical trichotomy for positively density-dependent stochastic matrix models

Consider the stochastic structured population model `X_{t+1} = A(X_t, ξ_{t+1}) X_t` on the
nonnegative cone `[0, ∞)^n`, where the environments `ξ_t` are i.i.d. in a separable metric
space, the matrix entries are continuous and nondecreasing in the population state (positive
feedback), some power of every matrix at a strictly positive state is strictly positive
(primitivity), and logarithmic moments are finite (assumptions A1–A5 of Schreiber). The
low-density growth rate `r₀` and the high-density growth rate `rInfty` are the almost sure
limits of `(1/t) log ‖A(0,ξ_t) ⋯ A(0,ξ_1)‖` and of `lim_{c→∞} (1/t) log ‖A(c1,ξ_t) ⋯ A(c1,ξ_1)‖`
(deterministic by the subadditive ergodic theorem; the finite-density rates are nondecreasing
in `c`). Then: if `r₀ > 0` every strictly positive trajectory has `‖X_t‖ → ∞` almost surely; if
`rInfty < 0` every trajectory tends to `0` almost surely; if `r₀ < 0 < rInfty` then trajectories
started small go extinct with probability arbitrarily close to `1` and trajectories started
large grow unboundedly with probability arbitrarily close to `1`.

## Main definitions

The model's matrix products, their log-norms and its trajectories are
`Domains.Biology.Dynamics.StochasticMatrixModel.matProduct`, `logNormMatProduct` and `traj`,
and the co-norm `co(M) = inf_{‖x‖=1} ‖Mx‖` is `MathlibExt.Matrix.conorm`.

## Main statements

* `positiveDensity_trichotomy`: **Theorem 3.1 of Schreiber** (arXiv:1701.08443v1): the
  unconditional-persistence, unconditional-extinction, and conditional
  persistence-and-extinction trichotomy for the growth rates `r₀` and `rInfty`.

## References

* S. J. Schreiber, *A dynamical trichotomy for structured populations experiencing positive
  density-dependence in stochastic environments*, Springer Proceedings in Mathematics &
  Statistics (2017), 55–66, https://doi.org/10.1007/978-981-10-6409-8_3; arXiv:1701.08443v1,
  Section 2 (assumptions A1–A5) and Section 3, Theorem 3.1,
  https://doi.org/10.48550/arXiv.1701.08443.
-/

@[expose] public section

namespace WantedExt.Biology.PositiveDensityTrichotomyWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix ENNReal
open MathlibExt.Matrix Domains.Biology.Dynamics.StochasticMatrixModel

attribute [local instance] Matrix.linftyOpNormedAddCommGroup

/-- **Dynamical trichotomy for positively density-dependent stochastic matrix models**
(Schreiber 2017, Theorem 3.1). For the model `X_{t+1} = A(X_t, ξ_{t+1}) X_t` on `[0,∞)^n`
satisfying A1–A5 (i.i.d. environments in a separable metric space; continuous nonnegative
entries; positive feedback; primitivity; finite logarithmic moments), there are deterministic
growth rates `r₀ : EReal` (possibly `-∞`) and `rInfty : EReal` (possibly `+∞`), with
finite-density rates `r c` nondecreasing in `c` and tending to `rInfty`, such that the
`(1/t) log ‖·‖` limits hold almost surely, and: if `r₀ > 0` then `‖X_t‖ → ∞` almost surely
for every `X_0 ≫ 0`; if `rInfty < 0` then `X_t → 0` almost surely from every nonnegative
`X_0`; if `r₀ < 0 < rInfty` then for every `ε > 0` there are `cstar > c_ > 0` with extinction
with probability at least `1 - ε` from `x ≤ c_ 1` and unbounded growth with probability at
least `1 - ε` from `x ≥ cstar 1` (conditional probabilities given `X_0 = x` are probabilities
over the environments for the trajectory from `x`).

The positivity of the dimension, measurability of the environments, the `ContinuousOn`
reading of A2 on the nonnegative cone, and the co-norm moment of A5 (stated as almost sure
positivity plus integrability of `log⁺` of the inverse, equivalent to the paper's finite
expectation) are supplied as made explicit here.

Sources: S. J. Schreiber, "A Dynamical Trichotomy for Structured Populations Experiencing
Positive Density-Dependence in Stochastic Environments", Springer Proceedings in Mathematics
& Statistics (2017), 55–66, https://doi.org/10.1007/978-981-10-6409-8_3; arXiv:1701.08443v1,
Section 2 (A1–A5) and Section 3, Theorem 3.1, https://doi.org/10.48550/arXiv.1701.08443. -/
public theorem_wanted positiveDensity_trichotomy {n : ℕ} (hn : 0 < n)
    {E : Type*} [MetricSpace E] [TopologicalSpace.SeparableSpace E] [MeasurableSpace E]
    [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → E) (hξmeas : ∀ t, Measurable (ξ t))
    (hξindep : iIndepFun ξ P) (hξident : ∀ t, IdentDistrib (ξ t) (ξ 0) P P)
    (A : (Fin n → ℝ) → E → Matrix (Fin n) (Fin n) ℝ)
    (hnonneg : ∀ x : Fin n → ℝ, 0 ≤ x → ∀ e : E, ∀ i j, 0 ≤ A x e i j)
    (hcont : ∀ i j, ContinuousOn (fun p : (Fin n → ℝ) × E => A p.1 p.2 i j)
      ({x : Fin n → ℝ | 0 ≤ x} ×ˢ univ))
    (hmono : ∀ x y : Fin n → ℝ, 0 ≤ x → 0 ≤ y → y ≤ x →
      ∀ e : E, ∀ i j, A y e i j ≤ A x e i j)
    (hprim : ∃ τ : ℕ, (∀ x : Fin n → ℝ, (∀ i, 0 < x i) → ∀ e : E, ∀ i j,
        0 < (A x e ^ τ) i j) ∧
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
        (∀ᵐ ω ∂P, 0 < conorm (matProduct A ξ (c • 1) τ ω)) ∧
        Integrable (fun ω => Real.posLog (conorm (matProduct A ξ (c • 1) τ ω))⁻¹) P)
    (hmom : ∀ c : ℝ, 0 ≤ c →
      Integrable (fun ω => Real.posLog ‖A (c • 1) (ξ 0 ω)‖) P) :
    ∃ r₀ : EReal, ∃ r : ℝ → EReal, ∃ rInfty : EReal,
      (∀ᵐ ω ∂P, Tendsto (fun t : ℕ => (((t : ℝ)⁻¹ : ℝ) : EReal) *
        logNormMatProduct A ξ 0 t ω) atTop (𝓝 r₀)) ∧
      (∀ c : ℝ, 0 ≤ c → ∀ᵐ ω ∂P, Tendsto (fun t : ℕ => (((t : ℝ)⁻¹ : ℝ) : EReal) *
        logNormMatProduct A ξ (c • 1) t ω) atTop (𝓝 (r c))) ∧
      MonotoneOn r (Ici 0) ∧
      Tendsto r atTop (𝓝 rInfty) ∧
      (0 < r₀ → ∀ x : Fin n → ℝ, (∀ i, 0 < x i) → ∀ᵐ ω ∂P,
        Tendsto (fun t : ℕ => ‖traj A ξ x t ω‖) atTop atTop) ∧
      (rInfty < 0 → ∀ x : Fin n → ℝ, 0 ≤ x → ∀ᵐ ω ∂P,
        Tendsto (fun t : ℕ => traj A ξ x t ω) atTop (𝓝 0)) ∧
      (r₀ < 0 ∧ 0 < rInfty → ∀ ε : ℝ, 0 < ε → ∃ cstar c_ : ℝ, cstar > c_ ∧ c_ > 0 ∧
        (∀ x : Fin n → ℝ, 0 ≤ x → x ≤ c_ • 1 →
          ENNReal.ofReal (1 - ε) ≤ P {ω | Tendsto (fun t : ℕ => traj A ξ x t ω) atTop (𝓝 0)}) ∧
        (∀ x : Fin n → ℝ, cstar • 1 ≤ x →
          ENNReal.ofReal (1 - ε) ≤ P {ω | Tendsto (fun t : ℕ => ‖traj A ξ x t ω‖) atTop atTop}))

end WantedExt.Biology.PositiveDensityTrichotomyWanted
