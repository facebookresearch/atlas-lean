/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.LinearAlgebra.Matrix.HurwitzBlockTriangular
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Evolutionarily stable responses to a premature vaccine

Singh, Agarwal, Shubham and Kavitha (2021) model a growing population facing an SIS epidemic in
which agents contact a vaccination facility at rate `ν` and vaccinate with a probability
`q(θ, ψ) = min {q̃(θ, ψ), 1}` that responds to the infected and vaccinated fractions `θ` and `ψ`.
Their ODE (11) for the fractions and a size variable `η`, without its indicator `1{η > δ}`, is
`field`. At a limit state an agent that vaccinates with probability `q` pays `utility`,
`u = q h(θ, ψ) + p_I(θ) (…)`, and a response is an evolutionarily stable strategy against static
mutations (ESS-AS, `IsESSAS`) when its equilibrium response is the unique static best response
(`bestResponses`) at its attractor (`IsAttractor`) and remains so when a small fraction of the
agents vaccinates with a constant probability.

For rates with `λ, ν > 0`, `r, d ≥ 0` and `b > d`, costs with `c_{v_1} ≥ 0` and
`c_{v_2}, c̄_{v_2} > 0`, a family of policies `π(β)` with untruncated responses `q̃ = β s` for a
continuous shape `s` that vanishes at `ψ = 0` (the source's families have `s = ψ`, `ψ (1 - ψ)`
and `θ ψ`), and no excess deaths (`d_e = 0`), `essas_classification` proves that the
non-vaccinating policy `π(0)` is an ESS-AS when `ρ < 1`, or when `ρ > 1` and `h_m > 0`; that,
when `ρ > 1` and `h_m < 0`, an ESS-AS exists iff some `π(β*)` has an attractor at `(θ_E, ψ_E)`
with `q = 1`, `q̃ ≠ 1`, `μ ρ > μ + 1` and `h(θ_E, ψ_E) < 0`; and that, when `ρ > 1` and
`h_m < 0`, every ESS-AS has `q = 1` and the endemic level `θ_E > 0`; and that, when
`μ ρ < μ + 1`, every policy with `β s(0, 1 / (1 + μ)) > 1` has an attractor at
`(0, 1 / (1 + μ))`, at which the disease is eradicated. For a continuous shape `s`
and under the same conditions on the rates and on `c_{v_2}, c̄_{v_2}`, `isESSAS_of_one_lt` gives
a vaccinating ESS-AS when `β s(θ_E, ψ_E) > 1`, `μ ρ > μ + 1` and `h(θ_E, ψ_E) < 0`.

## Main definitions

* `Params`, `Costs`: the rates and the costs.
* `field P q`: the ODE for a response `q`.
* `IsAttractor P q x`: `x` is an equilibrium in the state region that is locally asymptotically
  stable for the forward solutions starting in the state region.
* `utility P C q θ ψ`, `bestResponses P C θ ψ`: the cost of an agent and its static best
  responses at a limit state.
* `IsESSAS P C q x`: `q` is an ESS-AS at its attractor `x`.
* `IsAttractorOf F x`, `IsESSASOf F B q x`: the same two notions for any vector field `F` on the
  states and any best-response map `B`; `IsAttractor P q x` is `IsAttractorOf (field P q) x` and
  `IsESSAS P C q x` is `IsESSASOf (field P) (bestResponses P C) q x`.

Auxiliary notation: `affineBestResponses h c` (the minimizers over `[0, 1]` of `q ↦ q h + c`),
`rate` (`ϱ`), `region`, `IsSolution`, `infectionRisk` (`p_I`),
`sideEffectCost`, `infectionCost`, `incentive` (`h`), `response` (`min {β s, 1}`),
`mixResponse` (`(1 - ε) q + ε p`), `rho` (`ρ`), `mu` (`μ`), `hm` (`h_m`), `thetaE` and `psiE`
(`θ_E`, `ψ_E`).

## Main results

* `essas_classification`: under the conditions above, the source's Lemma 1 and Theorem 5 for
  `d_e = 0`, with the consequences that, when `ρ > 1` and `h_m < 0`, every ESS-AS has `q = 1` and
  the endemic level `θ_E > 0`, and that, when `μ ρ < μ + 1`, every policy with
  `β s(0, 1 / (1 + μ)) > 1` has an attractor at `(0, 1 / (1 + μ))`, at which the disease is
  eradicated (the source's Theorems 2 and 3 for its families `F_C` and `F_R`).
* `endemic_susceptible_eq`: with excess deaths, the zero of the `θ`-equation with `θ ≠ 0`
  (the source's Section 5); `endemic_susceptible_ne_inv_rho`, derived here: its converse, and
  that for `d_e > 0` it differs from `1 / ρ`.
* `isESSAS_of_one_lt`: for `d_e = 0`, `λ, ν > 0`, `r, d ≥ 0`, `b > d`, `c_{v_2}, c̄_{v_2} > 0`
  and a continuous shape `s`, a policy with `β s(θ_E, ψ_E) > 1` is an ESS-AS when
  `μ ρ > μ + 1` and `h(θ_E, ψ_E) < 0`.

## Implementation notes

* States are `x = (θ, ψ, η) : Fin 3 → ℝ` with the maximum norm. The equation for `η` is the
  source's, without its indicator `1{η > δ}`. Attractors are locally asymptotically stable
  equilibria in the sense of Lyapunov for the forward solutions that start in the state region.
* Attractors are found by Lyapunov's indirect method
  (`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`): the
  Jacobians are block triangular (`Matrix.isHurwitz_of_col_two_eq_zero`). For `d_e = 0`, the
  rates above and a response that vanishes at `ψ = 0`, the proof that no state `(0, 0, η)` is an
  attractor when `ρ > 1` uses solutions trapped in boxes
  (`MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc`).
* `p_I(θ) = λ θ / (λ θ + ν)` is the source's Eq. (12), and `c_{v_2} / 0` is read as `∞`, as the
  source's value of `h_m` requires.
* `MathlibExt.Dynamics.EquilibriumStability` states the stability notions for scalar equations,
  and `MathlibExt.Dynamics.DelayEquilibriumStability` measures initial data on a history, so
  `IsAttractor` states them for this state space; like them, it quantifies over the solutions
  that exist.
* ESS-AS is a population notion; Maynard Smith's evolutionary stability of a strategy of a
  symmetric game is `MathlibExt.GameTheory.EvolutionaryGame.IsEvolutionarilyStable`.

## References

* V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with premature
  vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021); published in
  Performance Evaluation Methodologies and Tools (VALUETOOLS 2021), Lecture Notes of the
  Institute for Computer Sciences, Social Informatics and Telecommunications Engineering (2021),
  185–206.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Domains.Biology.Epidemiology.PrematureVaccineESS

/-- **Rates of the vaccination game with a premature vaccine.** The infection rate `λ` (`lam`),
the recovery rate `r`, the birth rate `b`, the natural death rate `d`, the excess death rate `d_e`
of the infected (`de`) and the rate `ν` at which an agent contacts the vaccination facility. The
fields are arbitrary real numbers; each theorem states the conditions it uses.

Source: V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with
premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Section 2. -/
structure Params where
  /-- infection rate `λ` -/
  lam : ℝ
  /-- recovery rate `r` -/
  r : ℝ
  /-- birth rate `b` -/
  b : ℝ
  /-- natural death rate `d` -/
  d : ℝ
  /-- excess death rate `d_e` of the infected -/
  de : ℝ
  /-- rate `ν` at which an agent contacts the vaccination facility -/
  ν : ℝ

/-- **Costs of the vaccination game with a premature vaccine.** The cost `c_{v_1}` of the vaccine
(`cv1`), the side-effect cost scale `c_{v_2}` (`cv2`) and its cap `c̄_{v_2}` (`cvBar`), the cost
`c_{I_1}` of an infection (`cI1`) and the weight `c_{I_2}` of the perceived risk of death after an
infection (`cI2`). The fields are arbitrary real numbers; each theorem states the conditions it
uses.

Source: V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with
premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Section 2,
"Anticipated utility/cost of a user". -/
structure Costs where
  /-- cost `c_{v_1}` of the vaccine -/
  cv1 : ℝ
  /-- scale `c_{v_2}` of the perceived side-effect cost -/
  cv2 : ℝ
  /-- cap `c̄_{v_2}` of the perceived side-effect cost -/
  cvBar : ℝ
  /-- cost `c_{I_1}` of an infection -/
  cI1 : ℝ
  /-- weight `c_{I_2}` of the perceived risk of death after an infection -/
  cI2 : ℝ

variable (P : Params) (C : Costs)

-- `ϱ(θ, ψ) = b + d + d_e θ + λ θ φ + ν φ + r θ`, with `φ = 1 - θ - ψ`.
def rate (θ ψ : ℝ) : ℝ :=
  P.b + P.d + P.de * θ + P.lam * θ * (1 - θ - ψ) + P.ν * (1 - θ - ψ) + P.r * θ

/-- **ODE of the vaccination game with a premature vaccine.** For a response
`q : ℝ → ℝ → ℝ` (in the model, the vaccination probability at the infected and vaccinated
fractions `θ` and `ψ`; the definition takes any real function) and a state `x = (θ, ψ, η)`
(`x 0, x 1, x 2`), where `η` is the size variable, `field P q x` is

  `(θ / (η ϱ) (φ λ - r - d_e - (b - d_e θ)), 1 / (η ϱ) (q(θ, ψ) φ ν - (b - d_e θ) ψ),`
  `(b - d - d_e θ) / ϱ - η)`,

with `φ = 1 - θ - ψ` and `ϱ = b + d + d_e θ + λ θ φ + ν φ + r θ`; division by zero gives `0`.

Source: V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with
premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Section 3,
ODE (11), without its indicator `1{η > δ}`. Standard; not stated in the cited source: the
convention for division by zero. -/
noncomputable def field (q : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 / (x 2 * rate P (x 0) (x 1)) *
      ((1 - x 0 - x 1) * P.lam - P.r - P.de - (P.b - P.de * x 0)),
    1 / (x 2 * rate P (x 0) (x 1)) *
      (q (x 0) (x 1) * (1 - x 0 - x 1) * P.ν - (P.b - P.de * x 0) * x 1),
    (P.b - P.d - P.de * x 0) / rate P (x 0) (x 1) - x 2]

-- The state region: `θ, ψ ≥ 0`, `θ + ψ ≤ 1` (so `φ = 1 - θ - ψ ≥ 0`) and `η > 0`.
def region : Set (Fin 3 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 < x 2}

-- A forward solution of the ODE with response `q`: at every `t ≥ 0`, a two-sided derivative
-- equal to `field P q (γ t)`.
def IsSolution (q : ℝ → ℝ → ℝ) (γ : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt γ (field P q (γ t)) t

/-- **Attractor of a vector field on the states of a vaccination game.** For a vector field
`F` on the states `x = (θ, ψ, η)` (`x 0, x 1, x 2`), the state `x` is an attractor when it lies in
the state region (`θ, ψ ≥ 0`, `θ + ψ ≤ 1`, `η > 0`), satisfies `F x = 0`, and is locally
asymptotically stable in the sense of Lyapunov for the forward solutions of `x' = F x` that start
in the state region: for every `ε > 0` there is `δ > 0` such that every such solution `γ` (a path
with a two-sided derivative `F (γ t)` at every `t ≥ 0`) with `dist (γ 0) x < δ` stays within `ε`
of `x` for `t ≥ 0`, and there is `δ > 0` such that every such solution with `dist (γ 0) x < δ`
tends to `x`. Distances are those of the maximum norm. The notion quantifies over the solutions
that exist; it does not assert that solutions exist.

Source: V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with
premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Section 4 (the
attractors of ODE (11), "locally asymptotically stable in the sense of Lyapunov"); V. Singh and
V. Kavitha, "Stochastic vaccination game among influencers, leader and public",
arXiv:2304.02380v2 (2023), Section 3 (the attractors of its ODE (2), "locally asymptotically
stable equilibria in Lyapunov sense"). Standard; not stated in the cited sources: the maximum
norm. Not stated in the cited sources: the restriction to the solutions that start in the state
region. -/
def IsAttractorOf (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Prop :=
  x ∈ region ∧ F x = 0 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ γ : ℝ → Fin 3 → ℝ, (∀ t, 0 ≤ t → HasDerivAt γ (F (γ t)) t) →
      γ 0 ∈ region → dist (γ 0) x < δ → ∀ t, 0 ≤ t → dist (γ t) x < ε) ∧
    ∃ δ > 0, ∀ γ : ℝ → Fin 3 → ℝ, (∀ t, 0 ≤ t → HasDerivAt γ (F (γ t)) t) →
      γ 0 ∈ region → dist (γ 0) x < δ → Tendsto γ atTop (𝓝 x)

/-- **Attractor of the vaccination game with a premature vaccine.** For a response `q`, the state
`x = (θ, ψ, η)` is an attractor when it lies in the state region (`θ, ψ ≥ 0`, `θ + ψ ≤ 1`,
`η > 0`), is an equilibrium of `field P q`, and is locally asymptotically stable in the sense of
Lyapunov for the forward solutions that start in the state region: for every `ε > 0` there is
`δ > 0` such that every such solution `γ` (a path with a two-sided derivative
`field P q (γ t)` at every `t ≥ 0`) with `dist (γ 0) x < δ` stays within `ε` of `x` for `t ≥ 0`,
and there is `δ > 0` such that every such solution with `dist (γ 0) x < δ` tends to `x`.
Distances are those of the maximum norm. The notion quantifies over the solutions that exist; it
does not assert that solutions exist.

Source: V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with
premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Section 4 (the
attractors of ODE (11), "locally asymptotically stable in the sense of Lyapunov"). Standard; not
stated in the cited source: the maximum norm. Not stated in the cited source: the restriction to
the solutions that start in the state region. -/
def IsAttractor (q : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) : Prop := IsAttractorOf (field P q) x

-- The source's infection risk `p_I(θ) = λ θ / (λ θ + ν)` (division by zero gives `0`).
noncomputable def infectionRisk (θ : ℝ) : ℝ := P.lam * θ / (P.lam * θ + P.ν)

-- The perceived side-effect cost `min {c̄_{v_2}, c_{v_2} / ψ}`, with `c_{v_2} / 0` read as `∞`.
noncomputable def sideEffectCost (ψ : ℝ) : ℝ :=
  if ψ = 0 then C.cvBar else min C.cvBar (C.cv2 / ψ)

-- The perceived cost of infection `p_I(θ) (c_{I_1} + c_{I_2} d_e θ)`.
noncomputable def infectionCost (θ : ℝ) : ℝ := infectionRisk P θ * (C.cI1 + C.cI2 * P.de * θ)

-- The minimizers over `[0, 1]` of the affine cost `q ↦ q h + c`, for any real `h` and `c`.
def affineBestResponses (h c : ℝ) : Set ℝ :=
  {q | q ∈ Icc (0 : ℝ) 1 ∧ IsMinOn (fun q' => q' * h + c) (Icc 0 1) q}

-- The vaccination incentive `h(θ, ψ) = c_{v_1} + min {c̄_{v_2}, c_{v_2} / ψ} - p_I(θ) (…)`.
noncomputable def incentive (θ ψ : ℝ) : ℝ := C.cv1 + sideEffectCost C ψ - infectionCost P C θ

/-- **Utility of an agent in the vaccination game with a premature vaccine.** The cost
`utility P C q θ ψ = q h(θ, ψ) + p_I(θ) (c_{I_1} + c_{I_2} d_e θ)`, to be minimized, of an agent
that vaccinates with probability `q` at the infected and vaccinated fractions `θ` and `ψ` of a
limit state (the definition takes any real `q`, `θ` and `ψ`), where `p_I(θ) = λ θ / (λ θ + ν)` and
`h(θ, ψ) = c_{v_1} + min {c̄_{v_2}, c_{v_2} / ψ} - p_I(θ) (c_{I_1} + c_{I_2} d_e θ)`, with
`c_{v_2} / 0` read as `∞` (so the minimum is `c̄_{v_2}` at `ψ = 0`) and division by zero giving
`0` in `p_I`.

Source: V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with
premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Definition 2,
Eq. (2), and Eq. (12) for `p_I` and for the value `c̄_{v_2}` of the minimum at `ψ = 0`.
Standard; not stated in the cited source: the convention for division by zero in `p_I`. -/
noncomputable def utility (q θ ψ : ℝ) : ℝ := q * incentive P C θ ψ + infectionCost P C θ

/-- **Static best responses in the vaccination game with a premature vaccine.** At the infected
and vaccinated fractions `θ` and `ψ` of a limit state (the definition takes any real `θ` and `ψ`),
the vaccination probabilities `q ∈ [0, 1]` that minimize `utility P C q θ ψ` over `[0, 1]`.

Source: V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with
premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Definition 1
(the static best-response set `𝓑`). -/
noncomputable def bestResponses (θ ψ : ℝ) : Set ℝ :=
  affineBestResponses (incentive P C θ ψ) (infectionCost P C θ)

-- The response `q(θ, ψ) = min {β s(θ, ψ), 1}` of the policy `π(β)` of the family with shape `s`,
-- whose untruncated response is `q̃ = β s`; `β = 0` gives the non-vaccinating policy `π(0)`.
noncomputable def response (s : ℝ → ℝ → ℝ) (β : ℝ) : ℝ → ℝ → ℝ := fun θ ψ => min (β * s θ ψ) 1

-- The response `(1 - ε) q + ε p` of a population in which a fraction `ε` of mutants vaccinates
-- with the constant probability `p` and the others follow the response `q`.
def mixResponse (q : ℝ → ℝ → ℝ) (p ε : ℝ) : ℝ → ℝ → ℝ := fun θ ψ => (1 - ε) * q θ ψ + ε * p

/-- **ESS-AS for a family of vector fields and a best-response map.** Let `F q` be the vector field
on the states `x = (θ, ψ, η)` induced by a response `q : ℝ → ℝ → ℝ` and `B θ ψ` the set of static
best responses at the infected and vaccinated fractions `θ` and `ψ`. A response `q` is an ESS-AS
at the state `x` when `x` is an attractor of `F q` (`IsAttractorOf`), the equilibrium response
`q* = q(θ, ψ)` is the unique static best response at `(θ, ψ)` (`B θ ψ = {q*}`), and it stays so
against every static mutant: for every `p ∈ [0, 1]` there are states `y ε`, tending to `x` as
`ε → 0⁺`, such that for all small `ε > 0` the state `y ε` is an attractor of `F` at the response
`(1 - ε) q + ε p` (`mixResponse`), and `{q*}` is the static best-response set at its fractions.

Source: V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with
premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Definition 1
(ESS-AS) with the mutant population `π_ε(β, q)` of Section 2 and the attractor `Υ̂_ε` of
Appendix C, Lemma 6; V. Singh and V. Kavitha, "Stochastic vaccination game among influencers,
leader and public", arXiv:2304.02380v2 (2023), Definition 1 (ESSS), with the combined response
`ϖ_ε(q)` of Section 3 and the attractor `Υ*_ε` of Appendix A, Lemma 7. Not stated in the cited
sources: the choice of that attractor as one of a family of attractors tending to `x`. -/
def IsESSASOf (F : (ℝ → ℝ → ℝ) → (Fin 3 → ℝ) → Fin 3 → ℝ) (B : ℝ → ℝ → Set ℝ)
    (q : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) : Prop :=
  IsAttractorOf (F q) x ∧ B (x 0) (x 1) = {q (x 0) (x 1)} ∧
    ∀ p ∈ Icc (0 : ℝ) 1, ∃ y : ℝ → Fin 3 → ℝ, Tendsto y (𝓝[>] 0) (𝓝 x) ∧
      ∀ᶠ ε in 𝓝[>] 0, IsAttractorOf (F (mixResponse q p ε)) (y ε) ∧
        B (y ε 0) (y ε 1) = {q (x 0) (x 1)}

/-- **Evolutionarily stable strategy against static mutations in the premature-vaccine game.**
A response `q` is an ESS-AS at its limit state `x = (θ, ψ, η)` when `x` is an attractor of
`field P q` (`IsAttractor`), the equilibrium response `q* = q(θ, ψ)` is the unique static best
response at `(θ, ψ)` (`bestResponses P C θ ψ = {q*}`, which forces `q* ∈ [0, 1]`), and it stays
so against every static mutant: for every `p ∈ [0, 1]` there are states `y ε`, tending to `x`
as `ε → 0⁺`, such that for all small `ε > 0` the state `y ε` is an attractor of the population in
which a fraction `ε` of mutants vaccinates with probability `p` and the others follow `q`
(response `(1 - ε) q + ε p`), and `{q*}` is the static best-response set at its fractions.

Source: V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with
premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Definition 1
(ESS-AS), with the mutant population `π_ε(β, q)` of Section 2, whose vaccination term
`((1 - ε) q + ε p) φ ν` is that of Appendix C, Eq. (26), and whose attractor is the source's
`Υ̂_ε` of Appendix C, Lemma 6 (p. 26), which, for `ρ > 1` and `q̃ ≠ 1` at `x`, makes it the
unique attractor near `x`. Not stated in the cited source: the choice of that attractor as one of a
family of attractors tending to `x`, which coincides with it where Lemma 6 applies. -/
def IsESSAS (q : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) : Prop :=
  IsESSASOf (field P) (bestResponses P C) q x

-- `ρ = λ / (r + b + d_e)`.
noncomputable def rho : ℝ := P.lam / (P.r + P.b + P.de)

-- `μ = b / ν`.
noncomputable def mu : ℝ := P.b / P.ν

-- `h_m = h(1 - 1 / ρ, 0)`, the vaccination incentive in the unvaccinated endemic state.
noncomputable def hm : ℝ := incentive P C (1 - 1 / rho P) 0

-- `θ_E = 1 - 1 / ρ - 1 / (μ ρ)`.
noncomputable def thetaE : ℝ := 1 - 1 / rho P - 1 / (mu P * rho P)

-- `ψ_E = 1 / (μ ρ)`.
noncomputable def psiE : ℝ := 1 / (mu P * rho P)

variable {P C}

/-! ### Best responses -/

-- The utility is affine in `q` with slope `h`.
theorem utility_sub (q q' θ ψ : ℝ) :
    utility P C q θ ψ - utility P C q' θ ψ = (q - q') * incentive P C θ ψ := by
  simp only [utility]
  ring

-- For `h > 0`, `0` is the only minimizer over `[0, 1]` of `q ↦ q h + c`.
theorem affineBestResponses_eq_zero {h c : ℝ} (hh : 0 < h) : affineBestResponses h c = {0} := by
  ext q
  simp only [affineBestResponses, mem_ofPred_eq, mem_singleton_iff, isMinOn_iff, mem_Icc]
  constructor
  · rintro ⟨⟨hq0, -⟩, hmin⟩
    have h0 := hmin 0 ⟨le_rfl, zero_le_one⟩
    nlinarith
  · rintro rfl
    exact ⟨⟨le_rfl, zero_le_one⟩, fun q' hq' => by nlinarith [hq'.1]⟩

-- For `h < 0`, `1` is the only minimizer over `[0, 1]` of `q ↦ q h + c`.
theorem affineBestResponses_eq_one {h c : ℝ} (hh : h < 0) : affineBestResponses h c = {1} := by
  ext q
  simp only [affineBestResponses, mem_ofPred_eq, mem_singleton_iff, isMinOn_iff, mem_Icc]
  constructor
  · rintro ⟨⟨-, hq1⟩, hmin⟩
    have h1 := hmin 1 ⟨zero_le_one, le_rfl⟩
    nlinarith
  · rintro rfl
    exact ⟨⟨zero_le_one, le_rfl⟩, fun q' hq' => by nlinarith [hq'.2]⟩

-- If `q ↦ q h + c` has a unique minimizer `q` over `[0, 1]`, then `q = 0` and `h > 0`, or `q = 1`
-- and `h < 0`.
theorem eq_of_affineBestResponses_eq_singleton {h c q : ℝ} (hq : affineBestResponses h c = {q}) :
    (q = 0 ∧ 0 < h) ∨ (q = 1 ∧ h < 0) := by
  rcases lt_trichotomy h 0 with hneg | hzero | hpos
  · rw [affineBestResponses_eq_one hneg, singleton_eq_singleton_iff] at hq
    exact Or.inr ⟨hq.symm, hneg⟩
  · exfalso
    have hmem : ∀ q' ∈ Icc (0 : ℝ) 1, q' ∈ affineBestResponses h c := fun q' hq' =>
      ⟨hq', fun q'' _ => by simp [hzero]⟩
    have h0 := hmem 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hmem 1 ⟨zero_le_one, le_rfl⟩
    rw [hq, mem_singleton_iff] at h0 h1
    exact zero_ne_one (h0.trans h1.symm)
  · rw [affineBestResponses_eq_zero hpos, singleton_eq_singleton_iff] at hq
    exact Or.inl ⟨hq.symm, hpos⟩

-- A positive incentive makes `0` the unique best response.
theorem bestResponses_eq_zero {θ ψ : ℝ} (h : 0 < incentive P C θ ψ) :
    bestResponses P C θ ψ = {0} :=
  affineBestResponses_eq_zero h

-- A negative incentive makes `1` the unique best response.
theorem bestResponses_eq_one {θ ψ : ℝ} (h : incentive P C θ ψ < 0) :
    bestResponses P C θ ψ = {1} :=
  affineBestResponses_eq_one h

-- A unique best response is `0` with a positive incentive or `1` with a negative one.
theorem eq_of_bestResponses_eq_singleton {θ ψ q : ℝ} (h : bestResponses P C θ ψ = {q}) :
    (q = 0 ∧ 0 < incentive P C θ ψ) ∨ (q = 1 ∧ incentive P C θ ψ < 0) :=
  eq_of_affineBestResponses_eq_singleton h

/-! ### The vector field near an equilibrium -/

-- For `λ, r, ν, d_e ≥ 0` and `b + d > 0`, `ϱ > 0` (indeed `ϱ ≥ b + d`) when `θ ≥ 0` and
-- `φ = 1 - θ - ψ ≥ 0`.
theorem rate_pos (hlam : 0 ≤ P.lam) (hr : 0 ≤ P.r) (hν : 0 ≤ P.ν) (hde : 0 ≤ P.de)
    (hbd : 0 < P.b + P.d) {θ ψ : ℝ} (hθ : 0 ≤ θ) (hφ : 0 ≤ 1 - θ - ψ) : 0 < rate P θ ψ := by
  unfold rate
  have h1 : 0 ≤ P.lam * θ * (1 - θ - ψ) := by positivity
  have h2 : 0 ≤ P.ν * (1 - θ - ψ) := by positivity
  have h3 : 0 ≤ P.r * θ := by positivity
  have h4 : 0 ≤ P.de * θ := by positivity
  linarith

-- The coordinate projections of the state space.
private abbrev pr (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

-- The matrix that `hasFDerivAt_field_const` shows to be the Jacobian of the field of the
-- constant response `c` at `x`, for `d_e = 0`.
private noncomputable def jac (c : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(x 2 * rate P (x 0) (x 1))⁻¹ * ((1 - x 0 - x 1) * P.lam - P.r - P.b - x 0 * P.lam),
      (x 2 * rate P (x 0) (x 1))⁻¹ * (-(x 0 * P.lam)), 0;
    (x 2 * rate P (x 0) (x 1))⁻¹ * (-(c * P.ν)),
      (x 2 * rate P (x 0) (x 1))⁻¹ * (-(c * P.ν) - P.b), 0;
    -(rate P (x 0) (x 1) ^ 2)⁻¹ * (P.b - P.d) *
        (P.lam * (1 - x 0 - x 1) - P.lam * x 0 - P.ν + P.r),
      -(rate P (x 0) (x 1) ^ 2)⁻¹ * (P.b - P.d) * (-(P.lam * x 0) - P.ν), -1]

-- For `d_e = 0`, the field of a constant response `c` has the Jacobian `jac c x` at a state `x`
-- with `η ≠ 0` and `ϱ ≠ 0` where the numerators of the `θ`- and `ψ`-components vanish.
private theorem hasFDerivAt_field_const (hde : P.de = 0) (c : ℝ) {x : Fin 3 → ℝ}
    (hη : x 2 ≠ 0) (hϱ : rate P (x 0) (x 1) ≠ 0)
    (h1 : x 0 * ((1 - x 0 - x 1) * P.lam - P.r - P.b) = 0)
    (h2 : c * (1 - x 0 - x 1) * P.ν - P.b * x 1 = 0) :
    HasFDerivAt (field P fun _ _ => c)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jac (P := P) c x))) x := by
  have hX0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x
  have hX1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x
  have hX2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x
  -- `φ = 1 - θ - ψ`
  have hφ : HasFDerivAt (fun y : Fin 3 → ℝ => 1 - y 0 - y 1)
      (-pr 0 - pr 1) x := by
    convert ((hasFDerivAt_const (1 : ℝ) x).sub hX0).sub hX1 using 1
    ext v
    simp
  -- `ϱ`
  have hR : HasFDerivAt (fun y : Fin 3 → ℝ => rate P (y 0) (y 1))
      (P.lam • ((1 - x 0 - x 1) • pr 0 +
          x 0 • (-pr 0 - pr 1)) +
        P.ν • (-pr 0 - pr 1) +
        P.r • pr 0) x := by
    have := (((hasFDerivAt_const (P.b + P.d) x).add (hX0.const_mul P.de)).add
      ((hX0.const_mul P.lam).mul hφ)).add (hφ.const_mul P.ν) |>.add (hX0.const_mul P.r)
    convert this using 1
    · funext y
      simp only [rate, Pi.add_apply, Pi.mul_apply]
    · ext v
      simp [hde]
      ring
  have hne : x 2 * rate P (x 0) (x 1) ≠ 0 := mul_ne_zero hη hϱ
  -- `K = (η ϱ)⁻¹`, whose derivative is multiplied by a vanishing numerator
  have hK : HasFDerivAt (fun y : Fin 3 → ℝ => (y 2 * rate P (y 0) (y 1))⁻¹)
      (fderiv ℝ (fun y : Fin 3 → ℝ => (y 2 * rate P (y 0) (y 1))⁻¹) x) x :=
    ((hX2.differentiableAt.fun_mul hR.differentiableAt).fun_inv hne).hasFDerivAt
  -- the numerators of the first two components
  have hN1 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0 * ((1 - y 0 - y 1) * P.lam - P.r - P.b))
      (x 0 • (P.lam • (-pr 0 - pr 1)) + ((1 - x 0 - x 1) * P.lam - P.r - P.b) • pr 0) x :=
    hX0.fun_mul (((hφ.mul_const P.lam).sub_const P.r).sub_const P.b)
  have hN2 : HasFDerivAt (fun y : Fin 3 → ℝ => c * (1 - y 0 - y 1) * P.ν - P.b * y 1)
      ((c * P.ν) • (-pr 0 - pr 1) - P.b • pr 1) x := by
    convert ((hφ.const_mul c).mul_const P.ν).sub (hX1.const_mul P.b) using 1
    ext v
    simp
    ring
  have hC0 := hN1.fun_mul hK
  have hC1 := hN2.fun_mul hK
  rw [h1, zero_smul, zero_add] at hC0
  rw [h2, zero_smul, zero_add] at hC1
  have hC2 := (((hasFDerivAt_inv hϱ).comp x hR).const_mul (P.b - P.d)).sub hX2
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · convert hC0 using 1
    · funext y
      simp [field, hde, div_eq_mul_inv]
      ring
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
  · convert hC1 using 1
    · funext y
      simp [field, hde, div_eq_mul_inv]
      ring
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
  · convert hC2 using 1
    · funext y
      simp [field, hde, div_eq_mul_inv]
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring

-- For `λ, ν, b > 0`, `jac c x` is Hurwitz when `η ϱ > 0`, `c ≥ 0`, `θ ≥ 0` and
-- `A = φ λ - r - b ≤ 0`, with `A < 0` or `θ > 0`.
private theorem jac_isHurwitz (hlam : 0 < P.lam) (hν : 0 < P.ν) (hb : 0 < P.b) {c : ℝ}
    {x : Fin 3 → ℝ} (hk : 0 < x 2 * rate P (x 0) (x 1)) (hc : 0 ≤ c) (hx0 : 0 ≤ x 0)
    (hA : (1 - x 0 - x 1) * P.lam - P.r - P.b ≤ 0)
    (hstrict : (1 - x 0 - x 1) * P.lam - P.r - P.b < 0 ∨ 0 < x 0) :
    (jac (P := P) c x).IsHurwitz := by
  set k := (x 2 * rate P (x 0) (x 1))⁻¹ with hkdef
  set A := (1 - x 0 - x 1) * P.lam - P.r - P.b with hAdef
  have hkpos : 0 < k := inv_pos.2 hk
  have hcν : 0 ≤ c * P.ν := mul_nonneg hc hν.le
  have hx0l : 0 ≤ x 0 * P.lam := mul_nonneg hx0 hlam.le
  apply Matrix.isHurwitz_of_col_two_eq_zero
  · simp [jac]
  · simp [jac]
  · simp [jac]
  · simp only [jac, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    have : (1 - x 0 - x 1) * P.lam - P.r - P.b - x 0 * P.lam = A - x 0 * P.lam := by
      rw [hAdef]
    rw [this]
    nlinarith
  · simp only [jac, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    have : (1 - x 0 - x 1) * P.lam - P.r - P.b - x 0 * P.lam = A - x 0 * P.lam := by
      rw [hAdef]
    rw [this]
    have hexp : k * (A - x 0 * P.lam) * (k * (-(c * P.ν) - P.b)) -
        k * -(x 0 * P.lam) * (k * -(c * P.ν)) = k ^ 2 * (-A * (c * P.ν + P.b) +
          x 0 * P.lam * P.b) := by ring
    rw [hexp]
    have hk2 : 0 < k ^ 2 := by positivity
    apply mul_pos hk2
    rcases hstrict with h | h
    · have : 0 < -A * (c * P.ν + P.b) := mul_pos (by linarith) (by linarith)
      nlinarith
    · have : 0 < x 0 * P.lam * P.b := by positivity
      nlinarith

-- A zero `x` in the state region of a vector field `F` that is differentiable at `x` with a
-- Hurwitz Jacobian is an attractor of `F` (Lyapunov's indirect method,
-- `globalSolution_decay_of_hasFDerivAt`).
theorem isAttractorOf_of_hasFDerivAt {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hx : x ∈ region) (h0 : F x = 0)
    (hJ : HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) x)
    (hH : J.IsHurwitz) : IsAttractorOf F x := by
  obtain ⟨δ, K, α, hδ, hK, hα, hdecay⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt h0 hJ hH
  refine ⟨hx, h0, fun ε hε => ⟨min δ (ε / K), lt_min hδ (div_pos hε hK),
    fun γ hγ _ hγ0 t ht => ?_⟩, ⟨δ, hδ, fun γ hγ _ hγ0 => ?_⟩⟩
  · rw [dist_eq_norm] at hγ0 ⊢
    have hb := hdecay γ hγ (hγ0.trans_le (min_le_left _ _)) t ht
    have he : Real.exp (-(α * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hsmall : ‖γ 0 - x‖ < ε / K := hγ0.trans_le (min_le_right _ _)
    calc ‖γ t - x‖ ≤ K * Real.exp (-(α * t)) * ‖γ 0 - x‖ := hb
      _ ≤ K * 1 * ‖γ 0 - x‖ := by gcongr
      _ < K * 1 * (ε / K) := by rw [mul_one]; exact mul_lt_mul_of_pos_left hsmall hK
      _ = ε := by field_simp
  · rw [dist_eq_norm] at hγ0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hexp : Tendsto (fun t : ℝ => Real.exp (-(α * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
    have hlim : Tendsto (fun t : ℝ => K * Real.exp (-(α * t)) * ‖γ 0 - x‖) atTop (𝓝 0) := by
      simpa using (hexp.const_mul K).mul_const ‖γ 0 - x‖
    exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun t ht => hdecay γ hγ hγ0 t ht) hlim

-- An equilibrium in the state region with a Hurwitz Jacobian is an attractor
-- (Lyapunov's indirect method, `globalSolution_decay_of_hasFDerivAt`).
private theorem isAttractor_of_hasFDerivAt {q : ℝ → ℝ → ℝ} {x : Fin 3 → ℝ}
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hx : x ∈ region) (h0 : field P q x = 0)
    (hJ : HasFDerivAt (field P q) (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) x)
    (hH : J.IsHurwitz) : IsAttractor P q x :=
  isAttractorOf_of_hasFDerivAt hx h0 hJ hH

/-! ### Equilibria of constant responses -/

-- The standing hypotheses of the lemmas below are `λ, ν > 0`, `r, d ≥ 0`, `b > d` and
-- `d_e = 0`; under them `b, ρ, μ > 0`, `(1 / ρ) λ = r + b` and `μ ν = b`.
private theorem std_facts (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d) (hbd : P.d < P.b)
    (hν : 0 < P.ν) (hde : P.de = 0) :
    0 < P.b ∧ 0 < rho P ∧ 0 < mu P ∧ 1 / rho P * P.lam = P.r + P.b ∧ mu P * P.ν = P.b := by
  have hb : 0 < P.b := by linarith
  have hrb : 0 < P.r + P.b := by linarith
  refine ⟨hb, ?_, div_pos hb hν, ?_, ?_⟩
  · simp only [rho, hde, add_zero]
    positivity
  · simp only [rho, hde, add_zero]
    field_simp
  · simp only [mu]
    field_simp

-- The state `E(c)` with `θ = 1 - 1 / ρ - c / (μ ρ)`, `ψ = c / (μ ρ)` and `η = (b - d) / ϱ`;
-- under the standing hypotheses it is an equilibrium of the field of the constant response `c`,
-- endemic when `θ > 0`.
private noncomputable def endemicState (c : ℝ) : Fin 3 → ℝ :=
  ![1 - 1 / rho P - c / (mu P * rho P), c / (mu P * rho P),
    (P.b - P.d) / rate P (1 - 1 / rho P - c / (mu P * rho P)) (c / (mu P * rho P))]

-- The state `F(c)` with `θ = 0`, `ψ = c / (c + μ)` and `η = (b - d) / ϱ`; under the standing
-- hypotheses and for `c ≥ 0` it is a disease-free equilibrium of the field of the constant
-- response `c`.
private noncomputable def freeState (c : ℝ) : Fin 3 → ℝ :=
  ![0, c / (c + mu P), (P.b - P.d) / rate P 0 (c / (c + mu P))]

-- The components of the field for `d_e = 0`.
private theorem field_zero (hde : P.de = 0) (q : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) :
    field P q x 0 =
      x 0 * ((1 - x 0 - x 1) * P.lam - P.r - P.b) / (x 2 * rate P (x 0) (x 1)) := by
  simp [field, hde]
  ring

private theorem field_one (hde : P.de = 0) (q : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) :
    field P q x 1 =
      (q (x 0) (x 1) * (1 - x 0 - x 1) * P.ν - P.b * x 1) / (x 2 * rate P (x 0) (x 1)) := by
  simp [field, hde]
  ring

private theorem field_two (hde : P.de = 0) (q : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) :
    field P q x 2 = (P.b - P.d) / rate P (x 0) (x 1) - x 2 := by
  simp [field, hde]

-- Under the standing hypotheses (`λ, ν > 0`, `r, d ≥ 0`, `b > d`, `d_e = 0`), an equilibrium `x`
-- in the state region of a response equal to a constant `c ≥ 0` near `x` is an attractor when
-- `A = φ λ - r - b ≤ 0`, with `A < 0` or `θ > 0`.
private theorem isAttractor_of_const (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hν : 0 < P.ν) (hde : P.de = 0) {c : ℝ} (hc : 0 ≤ c) {x : Fin 3 → ℝ}
    (hx : x ∈ region) (h1 : x 0 * ((1 - x 0 - x 1) * P.lam - P.r - P.b) = 0)
    (h2 : c * (1 - x 0 - x 1) * P.ν - P.b * x 1 = 0)
    (h3 : x 2 = (P.b - P.d) / rate P (x 0) (x 1))
    (hA : (1 - x 0 - x 1) * P.lam - P.r - P.b ≤ 0)
    (hstrict : (1 - x 0 - x 1) * P.lam - P.r - P.b < 0 ∨ 0 < x 0) {q : ℝ → ℝ → ℝ}
    (hq : ∀ᶠ y in 𝓝 x, q (y 0) (y 1) = c) : IsAttractor P q x := by
  obtain ⟨hb, -, -, -, -⟩ := std_facts hlam hr hd hbd hν hde
  obtain ⟨hx0, hx1, hx01, hx2⟩ := hx
  have hϱ : 0 < rate P (x 0) (x 1) :=
    rate_pos hlam.le hr hν.le hde.ge (by linarith) hx0 (by linarith)
  have hfeq : field P q =ᶠ[𝓝 x] field P fun _ _ => c :=
    hq.mono fun y hy => by simp only [field, hy]
  have heq : field P (fun _ _ => c) x = 0 := by
    funext i
    match i with
    | 0 => rw [field_zero hde, h1, zero_div]; rfl
    | 1 => rw [field_one hde, h2, zero_div]; rfl
    | 2 => rw [field_two hde, ← h3, sub_self]; rfl
  have hJ := (hasFDerivAt_field_const hde c hx2.ne' hϱ.ne' h1 h2).congr_of_eventuallyEq hfeq
  exact isAttractor_of_hasFDerivAt ⟨hx0, hx1, hx01, hx2⟩ (hfeq.eq_of_nhds.trans heq) hJ
    (jac_isHurwitz hlam hν hb (mul_pos hx2 hϱ) hc hx0 hA hstrict)

-- Under the standing hypotheses (`λ, ν > 0`, `r, d ≥ 0`, `b > d`, `d_e = 0`), for `c ≥ 0`, if
-- the `θ` of `E(c)` is positive, then `E(c)` is an attractor of every response equal to `c` near
-- it.
private theorem endemicState_isAttractor (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hν : 0 < P.ν) (hde : P.de = 0) {c : ℝ} (hc : 0 ≤ c)
    (hθ : 0 < endemicState (P := P) c 0) {q : ℝ → ℝ → ℝ}
    (hq : ∀ᶠ y in 𝓝 (endemicState (P := P) c), q (y 0) (y 1) = c) :
    IsAttractor P q (endemicState (P := P) c) := by
  obtain ⟨hb, hρ, hμ, hρl, hμν⟩ := std_facts hlam hr hd hbd hν hde
  set x := endemicState (P := P) c with hxdef
  have hx0 : x 0 = 1 - 1 / rho P - c / (mu P * rho P) := rfl
  have hx1 : x 1 = c / (mu P * rho P) := rfl
  have hx2 : x 2 = (P.b - P.d) / rate P (x 0) (x 1) := rfl
  have hφ : 1 - x 0 - x 1 = 1 / rho P := by rw [hx0, hx1]; ring
  have hA : (1 - x 0 - x 1) * P.lam - P.r - P.b = 0 := by rw [hφ, hρl]; ring
  have h2 : c * (1 - x 0 - x 1) * P.ν - P.b * x 1 = 0 := by
    rw [hφ, hx1, ← hμν]
    field_simp
    ring
  have hρinv : 0 < 1 / rho P := by positivity
  have hϱ : 0 < rate P (x 0) (x 1) :=
    rate_pos hlam.le hr hν.le hde.ge (by linarith) hθ.le (by rw [hφ]; exact hρinv.le)
  have hreg : x ∈ region :=
    ⟨hθ.le, by rw [hx1]; positivity, by linarith, by rw [hx2]; exact div_pos (by linarith) hϱ⟩
  exact isAttractor_of_const hlam hr hd hbd hν hde hc hreg (by rw [hA, mul_zero]) h2 hx2 hA.le
    (Or.inr hθ) hq

-- Under the standing hypotheses (`λ, ν > 0`, `r, d ≥ 0`, `b > d`, `d_e = 0`), for `c ≥ 0` with
-- `ρ μ < c + μ`, `F(c)` is an attractor of every response equal to `c` near it.
private theorem freeState_isAttractor (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hν : 0 < P.ν) (hde : P.de = 0) {c : ℝ} (hc : 0 ≤ c)
    (hρμ : rho P * mu P < c + mu P) {q : ℝ → ℝ → ℝ}
    (hq : ∀ᶠ y in 𝓝 (freeState (P := P) c), q (y 0) (y 1) = c) :
    IsAttractor P q (freeState (P := P) c) := by
  obtain ⟨hb, hρ, hμ, hρl, hμν⟩ := std_facts hlam hr hd hbd hν hde
  set x := freeState (P := P) c with hxdef
  have hx0 : x 0 = 0 := rfl
  have hx1 : x 1 = c / (c + mu P) := rfl
  have hx2 : x 2 = (P.b - P.d) / rate P (x 0) (x 1) := rfl
  have hcμ : 0 < c + mu P := by linarith
  have hφ : 1 - x 0 - x 1 = mu P / (c + mu P) := by
    rw [hx0, hx1]
    field_simp
    ring
  have hrb : 0 < P.r + P.b := by linarith
  have hρdef : rho P = P.lam / (P.r + P.b) := by simp [rho, hde]
  have hA : (1 - x 0 - x 1) * P.lam - P.r - P.b < 0 := by
    rw [hφ]
    rw [hρdef, div_mul_eq_mul_div, div_lt_iff₀ hrb] at hρμ
    have : mu P / (c + mu P) * P.lam < P.r + P.b := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hcμ]
      nlinarith
    linarith
  have h2 : c * (1 - x 0 - x 1) * P.ν - P.b * x 1 = 0 := by
    rw [hφ, hx1, ← hμν]
    field_simp
    ring
  have hx1le : x 1 ≤ 1 := by
    rw [hx1, div_le_one hcμ]
    linarith
  have hϱ : 0 < rate P (x 0) (x 1) :=
    rate_pos hlam.le hr hν.le hde.ge (by linarith) (by rw [hx0]) (by rw [hx0]; linarith)
  have hreg : x ∈ region :=
    ⟨by rw [hx0], by rw [hx1]; positivity, by rw [hx0]; linarith,
      by rw [hx2]; exact div_pos (by linarith) hϱ⟩
  exact isAttractor_of_const hlam hr hd hbd hν hde hc hreg (by rw [hx0, zero_mul]) h2 hx2 hA.le
    (Or.inl hA) hq

-- Under the standing hypotheses (`λ, ν > 0`, `r, d ≥ 0`, `b > d`, `d_e = 0`), an equilibrium of
-- the field of a response `q` in the state region has `θ = 0` or `φ λ = r + b`, `q φ ν = b ψ`
-- and `η = (b - d) / ϱ`.
private theorem field_eq_zero_cases (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hν : 0 < P.ν) (hde : P.de = 0) {q : ℝ → ℝ → ℝ} {x : Fin 3 → ℝ}
    (hx : x ∈ region) (h0 : field P q x = 0) :
    (x 0 = 0 ∨ (1 - x 0 - x 1) * P.lam - P.r - P.b = 0) ∧
      q (x 0) (x 1) * (1 - x 0 - x 1) * P.ν - P.b * x 1 = 0 ∧
      x 2 = (P.b - P.d) / rate P (x 0) (x 1) := by
  obtain ⟨hx0, hx1, hx01, hx2⟩ := hx
  have hϱ : 0 < rate P (x 0) (x 1) :=
    rate_pos hlam.le hr hν.le hde.ge (by linarith) hx0 (by linarith)
  have hk : x 2 * rate P (x 0) (x 1) ≠ 0 := (mul_pos hx2 hϱ).ne'
  have c0 := congrFun h0 0
  have c1 := congrFun h0 1
  have c2 := congrFun h0 2
  rw [field_zero hde, Pi.zero_apply, div_eq_zero_iff, or_iff_left hk] at c0
  rw [field_one hde, Pi.zero_apply, div_eq_zero_iff, or_iff_left hk] at c1
  rw [field_two hde, Pi.zero_apply, sub_eq_zero] at c2
  exact ⟨mul_eq_zero.1 c0, c1, c2.symm⟩

-- The field of the constant response `0` is `C¹` at every state with `η ≠ 0` and `ϱ ≠ 0`.
private theorem contDiffAt_field_zero {y : Fin 3 → ℝ} (hη : y 2 ≠ 0)
    (hϱ : rate P (y 0) (y 1) ≠ 0) : ContDiffAt ℝ 1 (field P fun _ _ => 0) y := by
  have hR : ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ => rate P (z 0) (z 1)) y := by
    unfold rate
    fun_prop
  have hk : y 2 * rate P (y 0) (y 1) ≠ 0 := mul_ne_zero hη hϱ
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · change ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ => z 0 / (z 2 * rate P (z 0) (z 1)) *
      ((1 - z 0 - z 1) * P.lam - P.r - P.de - (P.b - P.de * z 0))) y
    exact (contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 0 y |>.div
      ((contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 2 y).mul hR) hk).mul (by fun_prop)
  · change ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ => 1 / (z 2 * rate P (z 0) (z 1)) *
      ((fun _ _ => (0 : ℝ)) (z 0) (z 1) * (1 - z 0 - z 1) * P.ν - (P.b - P.de * z 0) * z 1)) y
    exact (contDiffAt_const.div ((contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 2 y).mul hR) hk).mul
      (by fun_prop)
  · change ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ =>
      (P.b - P.d - P.de * z 0) / rate P (z 0) (z 1) - z 2) y
    exact ((by fun_prop : ContDiffAt ℝ 1 (fun z : Fin 3 → ℝ => P.b - P.d - P.de * z 0) y).div
      hR hϱ).sub (contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 2 y)

-- Under the standing hypotheses (`λ, ν > 0`, `r, d ≥ 0`, `b > d`, `d_e = 0`), when `ρ > 1`, no
-- state `(0, 0, η)` is an attractor of a vector field `F` that agrees on the face `ψ = 0` with
-- the field of the non-vaccinating response: forward solutions trapped in the boxes
-- `[θ₁, 1 - 1 / ρ] × {0} × [η₁, η₂]`, which start as close to it as wanted, keep `θ ≥ θ₁`
-- (`exists_forward_solution_in_Icc`).
theorem not_isAttractorOf_origin (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hν : 0 < P.ν) (hde : P.de = 0) (hρ1 : 1 < rho P)
    {F : (Fin 3 → ℝ) → Fin 3 → ℝ} (hF : ∀ y, y 1 = 0 → F y = field P (fun _ _ => 0) y)
    {x : Fin 3 → ℝ} (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    ¬ IsAttractorOf F x := by
  rintro ⟨hreg, h0, -, δ, hδ, hatt⟩
  obtain ⟨hb, hρ, -, hρl, -⟩ := std_facts hlam hr hd hbd hν hde
  have hbd' : 0 < P.b - P.d := by linarith
  have hbdpos : 0 < P.b + P.d := by linarith
  rw [hF x hx1] at h0
  obtain ⟨-, -, h3⟩ := field_eq_zero_cases hlam hr hd hbd hν hde hreg h0
  rw [hx0, hx1] at h3
  -- the box
  set θ₂ := 1 - 1 / rho P with hθ₂
  have hρinv : 1 / rho P < 1 := by rw [div_lt_one hρ]; exact hρ1
  have hρinv0 : 0 < 1 / rho P := by positivity
  have hθ₂pos : 0 < θ₂ := by linarith
  set θ₁ := min (δ / 2) (θ₂ / 2) with hθ₁
  have hθ₁pos : 0 < θ₁ := lt_min (by linarith) (by linarith)
  have hθ₁δ : θ₁ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hθ₁θ₂ : θ₁ ≤ θ₂ := (min_le_right _ _).trans (by linarith)
  set R := P.b + P.d + P.lam + P.ν + P.r with hR
  have hRge : P.b + P.d ≤ R := by linarith
  have hRpos : 0 < R := by linarith
  set η₁ := (P.b - P.d) / R with hη₁
  set η₂ := (P.b - P.d) / (P.b + P.d) with hη₂
  have hη₁pos : 0 < η₁ := div_pos hbd' hRpos
  have hη₁₂ : η₁ ≤ η₂ := div_le_div_of_nonneg_left hbd'.le hbdpos hRge
  have hrate : ∀ θ, 0 ≤ θ → θ ≤ 1 → P.b + P.d ≤ rate P θ 0 ∧ rate P θ 0 ≤ R := by
    intro θ h0θ h1θ
    simp only [rate, hde, zero_mul, add_zero, sub_zero, hR]
    have h4 : 0 ≤ θ * (1 - θ) := mul_nonneg h0θ (by linarith)
    have h5 : θ * (1 - θ) ≤ 1 := by nlinarith
    have e1 : P.lam * θ * (1 - θ) ≤ P.lam := by
      have := mul_le_mul_of_nonneg_left h5 hlam.le
      nlinarith
    have e2 : P.ν * (1 - θ) ≤ P.ν := by nlinarith
    have e3 : P.r * θ ≤ P.r := by nlinarith
    constructor <;> nlinarith [mul_nonneg hlam.le h4, mul_nonneg hν.le (sub_nonneg.2 h1θ),
      mul_nonneg hr h0θ]
  have hx2 : x 2 = (P.b - P.d) / rate P 0 0 := h3
  have hr00 := hrate 0 le_rfl zero_le_one
  have hx2lo : η₁ ≤ x 2 := by
    rw [hx2]
    exact div_le_div_of_nonneg_left hbd'.le (by linarith) hr00.2
  have hx2hi : x 2 ≤ η₂ := by
    rw [hx2]
    exact div_le_div_of_nonneg_left hbd'.le hbdpos hr00.1
  let lo : Fin 3 → ℝ := ![θ₁, 0, η₁]
  let hi : Fin 3 → ℝ := ![θ₂, 0, η₂]
  have hlohi : lo ≤ hi := by
    intro i
    fin_cases i
    · exact hθ₁θ₂
    · exact le_rfl
    · exact hη₁₂
  -- on the box `ψ = 0`, `θ ∈ [θ₁, θ₂]` and `η ∈ [η₁, η₂]`
  have hbox : ∀ y ∈ Icc lo hi, y 1 = 0 ∧ θ₁ ≤ y 0 ∧ y 0 ≤ θ₂ ∧ η₁ ≤ y 2 ∧ y 2 ≤ η₂ := by
    intro y hy
    exact ⟨le_antisymm (hy.2 1) (hy.1 1), hy.1 0, hy.2 0, hy.1 2, hy.2 2⟩
  have hϱbox : ∀ y ∈ Icc lo hi, P.b + P.d ≤ rate P (y 0) (y 1) ∧ rate P (y 0) (y 1) ≤ R := by
    intro y hy
    obtain ⟨hy1, hy0, hy0', -, -⟩ := hbox y hy
    rw [hy1]
    exact hrate (y 0) (by linarith) (by linarith)
  -- `F` equals the field of the constant response `0` on the box
  have hEq : EqOn (field P fun _ _ => 0) F (Icc lo hi) := fun y hy => (hF y (hbox y hy).1).symm
  have hcd : ContDiffOn ℝ 1 (field P fun _ _ => 0) (Icc lo hi) := by
    intro y hy
    obtain ⟨-, -, -, hy2, -⟩ := hbox y hy
    exact (contDiffAt_field_zero (by linarith) (by linarith [(hϱbox y hy).1])).contDiffWithinAt
  obtain ⟨K, hK⟩ := hcd.exists_lipschitzOnWith one_ne_zero (convex_Icc lo hi) isCompact_Icc
  have hKq : LipschitzOnWith K F (Icc lo hi) := by
    intro a ha c hc
    rw [← hEq ha, ← hEq hc]
    exact hK ha hc
  -- the field points into the box on its faces
  have hin : ∀ y ∈ Icc lo hi, ∀ i,
      (y i = lo i → 0 ≤ F y i) ∧ (y i = hi i → F y i ≤ 0) := by
    intro y hy i
    obtain ⟨hy1, hy0, hy0', hy2, -⟩ := hbox y hy
    rw [hF y hy1]
    have hϱ := hϱbox y hy
    have hk : 0 < y 2 * rate P (y 0) (y 1) := mul_pos (by linarith) (by linarith)
    have hk0 : 0 < y 2 * rate P (y 0) 0 := hy1 ▸ hk
    fin_cases i
    · rw [show (⟨0, by norm_num⟩ : Fin 3) = 0 from rfl, field_zero hde, hy1]
      refine ⟨fun h => div_nonneg (mul_nonneg (by linarith) ?_) hk0.le, fun h => ?_⟩
      · have : 1 / rho P ≤ 1 - y 0 := by
          have : y 0 = θ₁ := h
          linarith
        have h' : 1 / rho P * P.lam ≤ (1 - y 0) * P.lam := mul_le_mul_of_nonneg_right this hlam.le
        linarith
      · have hy0e : y 0 = θ₂ := h
        have : (1 - y 0 - 0) * P.lam - P.r - P.b = 0 := by rw [hy0e, hθ₂]; linarith
        rw [this, mul_zero, zero_div]
    · rw [show (⟨1, by norm_num⟩ : Fin 3) = 1 from rfl, field_one hde, hy1]
      simp
    · rw [show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl, field_two hde]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hy2e : y 2 = η₁ := h
        rw [hy2e, sub_nonneg]
        exact div_le_div_of_nonneg_left hbd'.le (by linarith) hϱ.2
      · have hy2e : y 2 = η₂ := h
        rw [hy2e, sub_nonpos]
        exact div_le_div_of_nonneg_left hbd'.le hbdpos hϱ.1
  -- the trapped solution from `(θ₁, 0, η)`
  let x₀ : Fin 3 → ℝ := ![θ₁, 0, x 2]
  have hx₀ : x₀ ∈ Icc lo hi := by
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    · exact le_rfl
    · exact le_rfl
    · exact hx2lo
    · exact hθ₁θ₂
    · exact le_rfl
    · exact hx2hi
  obtain ⟨γ, hγ0, hγbox, hγ⟩ :=
    MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc hlohi hKq hin 0 hx₀
  have hγsol : ∀ t, 0 ≤ t → HasDerivAt γ (F (γ t)) t := fun t ht => hγ t ht
  have hγreg : γ 0 ∈ region := by
    rw [hγ0]
    exact ⟨hθ₁pos.le, le_rfl, by simp only [x₀]; norm_num; linarith, by
      simp only [x₀]; norm_num; linarith⟩
  have hγdist : dist (γ 0) x < δ := by
    rw [hγ0, dist_pi_lt_iff hδ]
    intro i
    fin_cases i
    · simp [x₀, hx0, abs_of_pos hθ₁pos, hθ₁δ]
    · simp [x₀, hx1, hδ]
    · simp [x₀, hδ]
  have hlim := tendsto_pi_nhds.1 (hatt γ hγsol hγreg hγdist) 0
  rw [hx0] at hlim
  have hge : θ₁ ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun t ht => (hbox _ (hγbox t ht)).2.1)
  linarith

-- Under the standing hypotheses (`λ, ν > 0`, `r, d ≥ 0`, `b > d`, `d_e = 0`), when `ρ > 1`, no
-- state `(0, 0, η)` is an attractor of a response that vanishes at `ψ = 0`
-- (`not_isAttractorOf_origin`).
private theorem not_isAttractor_origin (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hν : 0 < P.ν) (hde : P.de = 0) (hρ1 : 1 < rho P) {q : ℝ → ℝ → ℝ}
    (hq : ∀ θ, q θ 0 = 0) {x : Fin 3 → ℝ} (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    ¬ IsAttractor P q x :=
  not_isAttractorOf_origin hlam hr hd hbd hν hde hρ1 (fun y hy1 => by simp only [field, hy1, hq])
    hx0 hx1

/-! ### Incentives, responses and branches of equilibria -/

-- The perceived side-effect cost is positive at `ψ ≥ 0` for `c_{v_2}, c̄_{v_2} > 0`.
theorem sideEffectCost_pos (hcv2 : 0 < C.cv2) (hcvBar : 0 < C.cvBar) {ψ : ℝ}
    (hψ : 0 ≤ ψ) : 0 < sideEffectCost C ψ := by
  unfold sideEffectCost
  split_ifs with h
  · exact hcvBar
  · exact lt_min hcvBar (div_pos hcv2 (lt_of_le_of_ne hψ (Ne.symm h)))

-- At `θ = 0` there is no infection risk, so the incentive at `ψ ≥ 0` is positive for
-- `c_{v_1} ≥ 0` and `c_{v_2}, c̄_{v_2} > 0`.
private theorem incentive_zero_pos (hcv1 : 0 ≤ C.cv1) (hcv2 : 0 < C.cv2) (hcvBar : 0 < C.cvBar)
    {ψ : ℝ} (hψ : 0 ≤ ψ) : 0 < incentive P C 0 ψ := by
  have := sideEffectCost_pos hcv2 hcvBar hψ
  simp only [incentive, infectionCost, infectionRisk, mul_zero, zero_div, zero_mul, sub_zero]
  linarith

-- The perceived side-effect cost is continuous within `[0, ∞)` at every `ψ₀ ≥ 0`, for
-- `c_{v_2}, c̄_{v_2} > 0`.
theorem continuousWithinAt_sideEffectCost (hcv2 : 0 < C.cv2) (hcvBar : 0 < C.cvBar)
    {ψ₀ : ℝ} (hψ₀ : 0 ≤ ψ₀) : ContinuousWithinAt (sideEffectCost C) (Ici 0) ψ₀ := by
  rcases hψ₀.eq_or_lt with h | h
  · subst h
    have hev : sideEffectCost C =ᶠ[𝓝[Ici 0] 0] fun _ => C.cvBar := by
      have hlt : ∀ᶠ ψ in 𝓝[Ici 0] (0 : ℝ), ψ < C.cv2 / C.cvBar :=
        nhdsWithin_le_nhds (gt_mem_nhds (div_pos hcv2 hcvBar))
      filter_upwards [hlt, self_mem_nhdsWithin] with ψ hψ hψ0
      unfold sideEffectCost
      split_ifs with h0
      · rfl
      · have hpos : 0 < ψ := lt_of_le_of_ne hψ0 (Ne.symm h0)
        refine min_eq_left ?_
        rw [le_div_iff₀ hpos]
        rw [lt_div_iff₀ hcvBar] at hψ
        linarith
    have hval : sideEffectCost C 0 = C.cvBar := by simp [sideEffectCost]
    exact (continuousWithinAt_const.congr_of_eventuallyEq hev hval)
  · have hev : sideEffectCost C =ᶠ[𝓝 ψ₀] fun ψ => min C.cvBar (C.cv2 / ψ) := by
      filter_upwards [lt_mem_nhds h] with ψ hψ
      simp [sideEffectCost, hψ.ne']
    have hc : ContinuousAt (fun ψ : ℝ => min C.cvBar (C.cv2 / ψ)) ψ₀ :=
      continuousAt_const.min (continuousAt_const.div continuousAt_id h.ne')
    exact (hc.congr_of_eventuallyEq hev).continuousWithinAt

-- For `λ ≥ 0`, `ν > 0` and `c_{v_2}, c̄_{v_2} > 0`, along states with `ψ ≥ 0` that tend to `x`
-- with `θ(x), ψ(x) ≥ 0`, the incentive tends to that at `x`.
private theorem tendsto_incentive (hlam : 0 ≤ P.lam) (hν : 0 < P.ν) (hcv2 : 0 < C.cv2)
    (hcvBar : 0 < C.cvBar) {l : Filter ℝ} {y : ℝ → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hy : Tendsto y l (𝓝 x)) (hy1 : ∀ᶠ ε in l, 0 ≤ y ε 1) (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    Tendsto (fun ε => incentive P C (y ε 0) (y ε 1)) l (𝓝 (incentive P C (x 0) (x 1))) := by
  have h0 := tendsto_pi_nhds.1 hy 0
  have h1 := tendsto_pi_nhds.1 hy 1
  have hside : Tendsto (fun ε => sideEffectCost C (y ε 1)) l (𝓝 (sideEffectCost C (x 1))) :=
    (continuousWithinAt_sideEffectCost hcv2 hcvBar hx1).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h1, hy1⟩)
  have hden : P.lam * x 0 + P.ν ≠ 0 := by nlinarith
  have hcost : ContinuousAt (infectionCost P C) (x 0) := by
    unfold infectionCost infectionRisk
    exact ((continuousAt_id.const_mul P.lam).div ((continuousAt_id.const_mul P.lam).add
      continuousAt_const) hden).mul (continuousAt_const.add (continuousAt_id.const_mul _))
  exact (tendsto_const_nhds.add hside).sub (hcost.tendsto.comp h0)

-- For a continuous shape `s`, where `β s > 1` the response `min {β s, 1}` is `1` nearby.
theorem eventually_response_eq_one {s : ℝ → ℝ → ℝ} (hs : Continuous (Function.uncurry s))
    {β : ℝ} {x : Fin 3 → ℝ} (hx : 1 < β * s (x 0) (x 1)) :
    ∀ᶠ y in 𝓝 x, response s β (y 0) (y 1) = 1 := by
  have hs' : Continuous fun y : Fin 3 → ℝ => s (y 0) (y 1) :=
    hs.comp₂ (continuous_apply 0) (continuous_apply 1)
  have hc : Continuous fun y : Fin 3 → ℝ => β * s (y 0) (y 1) := continuous_const.mul hs'
  filter_upwards [(hc.tendsto x).eventually (lt_mem_nhds hx)] with y hy
  exact min_eq_right hy.le

-- `E(c)` is continuous in `c` at every `c₀` such that `ϱ ≠ 0` at the fractions of `E(c₀)`.
private theorem continuousAt_endemicState {c₀ : ℝ}
    (hϱ : rate P (1 - 1 / rho P - c₀ / (mu P * rho P)) (c₀ / (mu P * rho P)) ≠ 0) :
    ContinuousAt (endemicState (P := P)) c₀ := by
  refine continuousAt_pi.2 fun i => ?_
  fin_cases i
  · exact (continuousAt_const.sub (continuousAt_id.div_const _))
  · exact continuousAt_id.div_const _
  · refine continuousAt_const.div ?_ hϱ
    unfold rate
    fun_prop

-- `F(c)` is continuous in `c` at every `c₀` with `c₀ + μ ≠ 0` such that `ϱ ≠ 0` at the
-- fractions of `F(c₀)`.
private theorem continuousAt_freeState {c₀ : ℝ} (hcμ : c₀ + mu P ≠ 0)
    (hϱ : rate P 0 (c₀ / (c₀ + mu P)) ≠ 0) : ContinuousAt (freeState (P := P)) c₀ := by
  have hψ : ContinuousAt (fun c : ℝ => c / (c + mu P)) c₀ :=
    continuousAt_id.div (continuousAt_id.add continuousAt_const) hcμ
  refine continuousAt_pi.2 fun i => ?_
  fin_cases i
  · exact continuousAt_const
  · exact hψ
  · refine continuousAt_const.div ?_ hϱ
    unfold rate
    exact (by fun_prop : Continuous fun ψ : ℝ => P.b + P.d + P.de * 0 + P.lam * 0 * (1 - 0 - ψ) +
      P.ν * (1 - 0 - ψ) + P.r * 0).continuousAt.comp hψ

/-! ### The non-vaccinating policy -/

-- Under the standing hypotheses (`λ, ν > 0`, `r, d ≥ 0`, `b > d`, `d_e = 0`), for `c_{v_1} ≥ 0`
-- and `c_{v_2}, c̄_{v_2} > 0`, if `ρ < 1`, the non-vaccinating policy `π(0)` of every family is
-- an ESS-AS at the disease-free state `F(0)`; the mutants' branch is `F(ε p)`.
private theorem isESSAS_zero_of_rho_lt_one (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hν : 0 < P.ν) (hde : P.de = 0) (hcv1 : 0 ≤ C.cv1) (hcv2 : 0 < C.cv2)
    (hcvBar : 0 < C.cvBar) (s : ℝ → ℝ → ℝ) (hρ1 : rho P < 1) :
    IsESSAS P C (response s 0) (freeState (P := P) 0) := by
  obtain ⟨hb, hρ, hμ, -, -⟩ := std_facts hlam hr hd hbd hν hde
  have hresp : ∀ θ ψ, response s 0 θ ψ = 0 := fun θ ψ => by simp [response]
  have hmix : ∀ p ε θ ψ, mixResponse (response s 0) p ε θ ψ = ε * p := fun p ε θ ψ => by
    simp [mixResponse, hresp]
  have hx0 : freeState (P := P) 0 0 = 0 := rfl
  have hx1 : freeState (P := P) 0 1 = 0 := by simp [freeState]
  refine ⟨freeState_isAttractor hlam hr hd hbd hν hde le_rfl (by nlinarith)
    (Eventually.of_forall fun y => hresp _ _), ?_, fun p hp => ?_⟩
  · rw [hx0, hx1, hresp]
    exact bestResponses_eq_zero (incentive_zero_pos hcv1 hcv2 hcvBar le_rfl)
  refine ⟨fun ε => freeState (P := P) (ε * p), ?_, ?_⟩
  · have hϱ : rate P 0 (0 / (0 + mu P)) ≠ 0 :=
      (rate_pos hlam.le hr hν.le hde.ge (by linarith) le_rfl (by simp)).ne'
    have hc := continuousAt_freeState (P := P) (by simpa using hμ.ne') hϱ
    have hlin : Tendsto (fun ε : ℝ => ε * p) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => ε * p) (𝓝 0) (𝓝 (0 * p)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    exact hc.tendsto.comp hlin
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεp : 0 ≤ ε * p := mul_nonneg (le_of_lt hε) hp.1
    refine ⟨freeState_isAttractor hlam hr hd hbd hν hde hεp (by nlinarith)
      (Eventually.of_forall fun y => hmix _ _ _ _), ?_⟩
    rw [hx0, hx1, hresp]
    have h0 : freeState (P := P) (ε * p) 0 = 0 := rfl
    have h1 : 0 ≤ freeState (P := P) (ε * p) 1 := by
      simp only [freeState, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact div_nonneg hεp (by linarith)
    rw [h0]
    exact bestResponses_eq_zero (incentive_zero_pos hcv1 hcv2 hcvBar h1)

-- Under the standing hypotheses (`λ, ν > 0`, `r, d ≥ 0`, `b > d`, `d_e = 0`), for
-- `c_{v_2}, c̄_{v_2} > 0`, if `ρ > 1` and `h_m > 0`, the non-vaccinating policy `π(0)` of every
-- family is an ESS-AS at the unvaccinated endemic state `E(0) = (1 - 1 / ρ, 0, η)`; the mutants'
-- branch is `E(ε p)`.
private theorem isESSAS_zero_of_hm_pos (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hν : 0 < P.ν) (hde : P.de = 0) (hcv2 : 0 < C.cv2)
    (hcvBar : 0 < C.cvBar) (s : ℝ → ℝ → ℝ) (hρ1 : 1 < rho P) (hm0 : 0 < hm P C) :
    IsESSAS P C (response s 0) (endemicState (P := P) 0) := by
  obtain ⟨hb, hρ, hμ, -, -⟩ := std_facts hlam hr hd hbd hν hde
  have hresp : ∀ θ ψ, response s 0 θ ψ = 0 := fun θ ψ => by simp [response]
  have hmix : ∀ p ε θ ψ, mixResponse (response s 0) p ε θ ψ = ε * p := fun p ε θ ψ => by
    simp [mixResponse, hresp]
  have hρinv : 1 / rho P < 1 := by rw [div_lt_one hρ]; exact hρ1
  have hρinv0 : 0 < 1 / rho P := by positivity
  have hx0 : endemicState (P := P) 0 0 = 1 - 1 / rho P := by simp [endemicState]
  have hx1 : endemicState (P := P) 0 1 = 0 := by simp [endemicState]
  have hθ : 0 < endemicState (P := P) 0 0 := by rw [hx0]; linarith
  refine ⟨endemicState_isAttractor hlam hr hd hbd hν hde le_rfl hθ
    (Eventually.of_forall fun y => hresp _ _), ?_, fun p hp => ?_⟩
  · rw [hresp, hx0, hx1]
    exact bestResponses_eq_zero hm0
  have hϱ : rate P (1 - 1 / rho P - 0 / (mu P * rho P)) (0 / (mu P * rho P)) ≠ 0 :=
    (rate_pos hlam.le hr hν.le hde.ge (by linarith) (by simp only [zero_div, sub_zero]; linarith)
      (by simp only [zero_div, sub_zero]; linarith)).ne'
  have hc := continuousAt_endemicState (P := P) hϱ
  have hlin : Tendsto (fun ε : ℝ => ε * p) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ε * p) (𝓝 0) (𝓝 (0 * p)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hy : Tendsto (fun ε => endemicState (P := P) (ε * p)) (𝓝[>] 0)
      (𝓝 (endemicState (P := P) 0)) := hc.tendsto.comp hlin
  have hy1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ endemicState (P := P) (ε * p) 1 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [endemicState, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact div_nonneg (mul_nonneg (le_of_lt hε) hp.1) (by positivity)
  have hθev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < endemicState (P := P) (ε * p) 0 :=
    (tendsto_pi_nhds.1 hy 0).eventually (lt_mem_nhds hθ)
  have hinc := tendsto_incentive (P := P) (C := C) hlam.le hν hcv2 hcvBar hy hy1 hθ.le
    (by rw [hx1])
  rw [hx0, hx1] at hinc
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < incentive P C (endemicState (P := P) (ε * p) 0) (endemicState (P := P) (ε * p) 1) :=
    hinc.eventually (lt_mem_nhds hm0)
  refine ⟨fun ε => endemicState (P := P) (ε * p), hy, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hθev, hpos] with ε hε hθε hposε
  refine ⟨endemicState_isAttractor hlam hr hd hbd hν hde (mul_nonneg (le_of_lt hε) hp.1) hθε
    (Eventually.of_forall fun y => hmix _ _ _ _), ?_⟩
  rw [hresp]
  exact bestResponses_eq_zero hposε

/-! ### Vaccinating policies -/

-- For `ρ, μ > 0`, `θ_E > 0` exactly when `μ ρ > μ + 1`.
private theorem thetaE_pos_iff (hρ : 0 < rho P) (hμ : 0 < mu P) :
    0 < thetaE P ↔ mu P + 1 < mu P * rho P := by
  have hμρ : 0 < mu P * rho P := mul_pos hμ hρ
  have h : thetaE P = (mu P * rho P - mu P - 1) / (mu P * rho P) := by
    unfold thetaE
    field_simp
  rw [h, div_pos_iff_of_pos_right hμρ]
  constructor <;> intro h' <;> linarith

-- Under the standing hypotheses (`λ, ν > 0`, `r, d ≥ 0`, `b > d`, `d_e = 0`), for
-- `c_{v_2}, c̄_{v_2} > 0` and a continuous shape `s`: if `π(β)` has an attractor `x` with the
-- fractions `(θ_E, ψ_E)`, at which `q = 1` and `β s ≠ 1`, and if `θ_E > 0` and
-- `h(θ_E, ψ_E) < 0`, then `π(β)` is an ESS-AS at `x`; the mutants' branch is `E((1 - ε) + ε p)`.
private theorem isESSAS_of_vaccinating (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hν : 0 < P.ν) (hde : P.de = 0) (hcv2 : 0 < C.cv2)
    (hcvBar : 0 < C.cvBar) {s : ℝ → ℝ → ℝ} (hs : Continuous (Function.uncurry s)) {β : ℝ}
    {x : Fin 3 → ℝ} (hx : IsAttractor P (response s β) x) (hx0 : x 0 = thetaE P)
    (hx1 : x 1 = psiE P) (hq1 : response s β (thetaE P) (psiE P) = 1)
    (hβs : β * s (thetaE P) (psiE P) ≠ 1) (hθE : 0 < thetaE P)
    (hh : incentive P C (thetaE P) (psiE P) < 0) : IsESSAS P C (response s β) x := by
  obtain ⟨hb, hρ, hμ, -, -⟩ := std_facts hlam hr hd hbd hν hde
  have hgt : 1 < β * s (x 0) (x 1) := by
    rw [hx0, hx1]
    have hle : 1 ≤ β * s (thetaE P) (psiE P) := by
      by_contra hlt
      push Not at hlt
      have h' : response s β (thetaE P) (psiE P) = β * s (thetaE P) (psiE P) :=
        min_eq_left hlt.le
      linarith
    exact lt_of_le_of_ne hle (Ne.symm hβs)
  obtain ⟨-, -, h3⟩ := field_eq_zero_cases hlam hr hd hbd hν hde hx.1 hx.2.1
  obtain ⟨hreg0, hreg1, hreg01, hreg2⟩ := hx.1
  have hϱx : 0 < rate P (x 0) (x 1) :=
    rate_pos hlam.le hr hν.le hde.ge (by linarith) hreg0 (by linarith)
  have hxE : endemicState (P := P) 1 = x := by
    funext i
    fin_cases i
    · exact hx0.symm
    · exact hx1.symm
    · change (P.b - P.d) / rate P (1 - 1 / rho P - 1 / (mu P * rho P)) (1 / (mu P * rho P)) = x 2
      rw [h3, hx0, hx1]
      rfl
  have hev := (eventually_response_eq_one hs hgt).eventually_nhds
  refine ⟨hx, ?_, fun p hp => ?_⟩
  · rw [hx0, hx1, hq1]
    exact bestResponses_eq_one hh
  set c : ℝ → ℝ := fun ε => (1 - ε) * 1 + ε * p with hcdef
  have hc : Tendsto c (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous c := by fun_prop
    have h1 : c 0 = 1 := by simp [c]
    exact tendsto_nhdsWithin_of_tendsto_nhds (h1 ▸ hcont.tendsto 0)
  have hϱ : rate P (1 - 1 / rho P - 1 / (mu P * rho P)) (1 / (mu P * rho P)) ≠ 0 := by
    have : rate P (x 0) (x 1) = rate P (1 - 1 / rho P - 1 / (mu P * rho P))
        (1 / (mu P * rho P)) := by rw [hx0, hx1]; rfl
    rw [← this]
    exact hϱx.ne'
  have hy : Tendsto (fun ε => endemicState (P := P) (c ε)) (𝓝[>] 0) (𝓝 x) := by
    rw [← hxE]
    exact (continuousAt_endemicState hϱ).tendsto.comp hc
  have hcpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ c ε := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    simp only [c]
    nlinarith [hε.1, hε.2, hp.1]
  have hy1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ endemicState (P := P) (c ε) 1 := by
    filter_upwards [hcpos] with ε hε
    simp only [endemicState, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact div_nonneg hε (by positivity)
  have hθev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < endemicState (P := P) (c ε) 0 :=
    (tendsto_pi_nhds.1 hy 0).eventually (lt_mem_nhds (hx0 ▸ hθE))
  have hinc := tendsto_incentive (P := P) (C := C) hlam.le hν hcv2 hcvBar hy hy1 hreg0 hreg1
  rw [hx0, hx1] at hinc
  have hneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      incentive P C (endemicState (P := P) (c ε) 0) (endemicState (P := P) (c ε) 1) < 0 :=
    hinc.eventually (gt_mem_nhds hh)
  have hq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ w in 𝓝 (endemicState (P := P) (c ε)),
      response s β (w 0) (w 1) = 1 := hy.eventually hev
  refine ⟨fun ε => endemicState (P := P) (c ε), hy, ?_⟩
  filter_upwards [hcpos, hθev, hneg, hq] with ε hcε hθε hnegε hqε
  refine ⟨endemicState_isAttractor hlam hr hd hbd hν hde hcε hθε
    (hqε.mono fun w hw => by simp only [mixResponse, hw, c]), ?_⟩
  rw [hx0, hx1, hq1]
  exact bestResponses_eq_one hnegε

-- Under the standing hypotheses (`λ, ν > 0`, `r, d ≥ 0`, `b > d`, `d_e = 0`), for `c_{v_1} ≥ 0`
-- and `c_{v_2}, c̄_{v_2} > 0`, when `ρ > 1` and `h_m < 0`, an ESS-AS of a policy `π(β)` of a
-- family whose shape vanishes at `ψ = 0` has `q = 1` at its state, whose fractions are
-- `(θ_E, ψ_E)`, with `θ_E > 0` and `h(θ_E, ψ_E) < 0`.
private theorem vaccinating_of_isESSAS (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hν : 0 < P.ν) (hde : P.de = 0) (hcv1 : 0 ≤ C.cv1) (hcv2 : 0 < C.cv2)
    (hcvBar : 0 < C.cvBar) {s : ℝ → ℝ → ℝ} (hs0 : ∀ θ, s θ 0 = 0) (hρ1 : 1 < rho P)
    (hm0 : hm P C < 0) {β : ℝ} {x : Fin 3 → ℝ} (hx : IsESSAS P C (response s β) x) :
    response s β (x 0) (x 1) = 1 ∧ x 0 = thetaE P ∧ x 1 = psiE P ∧ 0 < thetaE P ∧
      incentive P C (thetaE P) (psiE P) < 0 := by
  obtain ⟨hb, hρ, hμ, hρl, hμν⟩ := std_facts hlam hr hd hbd hν hde
  obtain ⟨hatt, hB, -⟩ := hx
  obtain ⟨hcase, h2, -⟩ := field_eq_zero_cases hlam hr hd hbd hν hde hatt.1 hatt.2.1
  obtain ⟨hx0, hx1, hx01, hx2⟩ := hatt.1
  rcases eq_of_bestResponses_eq_singleton hB with ⟨hq0, hpos⟩ | ⟨hq1, hneg⟩
  · exfalso
    rw [hq0] at h2
    have hψ : x 1 = 0 := by nlinarith
    rcases hcase with hθ | hA
    · exact not_isAttractor_origin hlam hr hd hbd hν hde hρ1
        (fun θ => by simp [response, hs0]) hθ hψ hatt
    · have hθ : x 0 = 1 - 1 / rho P := by
        rw [hψ] at hA
        have : (1 - x 0) * P.lam = 1 / rho P * P.lam := by rw [hρl]; linarith
        have := mul_right_cancel₀ hlam.ne' this
        linarith
      have : incentive P C (x 0) (x 1) = hm P C := by rw [hθ, hψ]; rfl
      linarith
  · rw [hq1] at h2
    have hx0ne : x 0 ≠ 0 := by
      intro h
      have := incentive_zero_pos (P := P) hcv1 hcv2 hcvBar hx1
      rw [h] at hneg
      linarith
    have hA := hcase.resolve_left hx0ne
    have hφ : 1 - x 0 - x 1 = 1 / rho P := by
      have : (1 - x 0 - x 1) * P.lam = 1 / rho P * P.lam := by rw [hρl]; linarith
      exact mul_right_cancel₀ hlam.ne' this
    have hψ : x 1 = psiE P := by
      rw [hφ, ← hμν] at h2
      have h2' : (1 / rho P - mu P * x 1) * P.ν = 0 := by rw [← h2]; ring
      have h3 : 1 / rho P - mu P * x 1 = 0 := (mul_eq_zero.1 h2').resolve_right hν.ne'
      have h4 : mu P * x 1 * rho P = 1 := by
        rw [show mu P * x 1 = 1 / rho P by linarith]
        field_simp
      unfold psiE
      rw [eq_div_iff (mul_pos hμ hρ).ne']
      linear_combination h4
    have hθ : x 0 = thetaE P := by
      unfold thetaE
      unfold psiE at hψ
      linarith
    have hθpos : 0 < thetaE P := hθ ▸ lt_of_le_of_ne hx0 (Ne.symm hx0ne)
    exact ⟨hq1, hθ, hψ, hθpos, by rw [← hθ, ← hψ]; exact hneg⟩

-- Under the standing hypotheses (`λ, ν > 0`, `r, d ≥ 0`, `b > d`, `d_e = 0`), for `c_{v_1} ≥ 0`,
-- `c_{v_2}, c̄_{v_2} > 0`, a continuous shape `s` vanishing at `ψ = 0`, `ρ > 1` and `h_m < 0`:
-- if a policy `π(β)` with `β ≥ 0` is an ESS-AS, then `π(2 β)` satisfies the conditions (i) and
-- (ii) of the theorem: `2 β > 0`, an attractor at `(θ_E, ψ_E)` with `q = 1` and `q̃ ≠ 1`,
-- `μ ρ > μ + 1` and `h(θ_E, ψ_E) < 0`.
private theorem exists_vaccinating_of_isESSAS (hlam : 0 < P.lam) (hr : 0 ≤ P.r)
    (hd : 0 ≤ P.d) (hbd : P.d < P.b) (hν : 0 < P.ν) (hde : P.de = 0) (hcv1 : 0 ≤ C.cv1)
    (hcv2 : 0 < C.cv2) (hcvBar : 0 < C.cvBar) {s : ℝ → ℝ → ℝ}
    (hs : Continuous (Function.uncurry s)) (hs0 : ∀ θ, s θ 0 = 0) (hρ1 : 1 < rho P)
    (hm0 : hm P C < 0) {β : ℝ} (hβ : 0 ≤ β) {x : Fin 3 → ℝ}
    (hx : IsESSAS P C (response s β) x) :
    ∃ β', 0 < β' ∧ ∃ x', IsAttractor P (response s β') x' ∧ x' 0 = thetaE P ∧
      x' 1 = psiE P ∧ response s β' (thetaE P) (psiE P) = 1 ∧
      β' * s (thetaE P) (psiE P) ≠ 1 ∧ mu P + 1 < mu P * rho P ∧
      incentive P C (thetaE P) (psiE P) < 0 := by
  obtain ⟨hb, hρ, hμ, -, -⟩ := std_facts hlam hr hd hbd hν hde
  obtain ⟨hq1, hx0, hx1, hθE, hh⟩ :=
    vaccinating_of_isESSAS hlam hr hd hbd hν hde hcv1 hcv2 hcvBar hs0 hρ1 hm0 hx
  have h1 : 1 ≤ β * s (thetaE P) (psiE P) := by
    rw [← hx0, ← hx1]
    by_contra hlt
    push Not at hlt
    have h' : response s β (x 0) (x 1) = β * s (x 0) (x 1) := min_eq_left hlt.le
    linarith
  have hβpos : 0 < β := by
    rcases hβ.eq_or_lt with h | h
    · rw [← h, zero_mul] at h1
      linarith
    · exact h
  have h2 : 1 < 2 * β * s (thetaE P) (psiE P) := by nlinarith
  refine ⟨2 * β, by linarith, endemicState (P := P) 1, ?_, rfl, rfl, min_eq_right h2.le,
    h2.ne', (thetaE_pos_iff hρ hμ).1 hθE, hh⟩
  exact endemicState_isAttractor hlam hr hd hbd hν hde zero_le_one hθE
    (eventually_response_eq_one hs h2)

-- Under the standing hypotheses (`λ, ν > 0`, `r, d ≥ 0`, `b > d`, `d_e = 0`), for a continuous
-- shape `s`, if `μ ρ < μ + 1` and `β s(0, 1 / (1 + μ)) > 1`, the policy `π(β)` has the attractor
-- `F(1) = (0, 1 / (1 + μ), η)`, at which the disease is eradicated.
private theorem exists_eradicating_attractor (hlam : 0 < P.lam) (hr : 0 ≤ P.r) (hd : 0 ≤ P.d)
    (hbd : P.d < P.b) (hν : 0 < P.ν) (hde : P.de = 0) {s : ℝ → ℝ → ℝ}
    (hs : Continuous (Function.uncurry s)) (hμρ : mu P * rho P < mu P + 1) {β : ℝ}
    (hβ : 1 < β * s 0 (1 / (1 + mu P))) :
    ∃ x, IsAttractor P (response s β) x ∧ x 0 = 0 ∧ x 1 = 1 / (1 + mu P) := by
  have hx1 : freeState (P := P) 1 1 = 1 / (1 + mu P) := rfl
  refine ⟨freeState (P := P) 1, freeState_isAttractor hlam hr hd hbd hν hde zero_le_one
    (by linarith) (eventually_response_eq_one hs ?_), rfl, hx1⟩
  rw [hx1]
  exact hβ

/-! ### The theorem -/

/-- **Vaccinating ESS-AS of the premature-vaccine game for a large response coefficient.** Let
the rates satisfy `λ > 0`, `r, d ≥ 0`, `b > d`, `ν > 0` and `d_e = 0`, and the costs
`c_{v_2}, c̄_{v_2} > 0`. Let `s` be a continuous shape and `π(β)` the policy with the response
`q = min {β s, 1}` (`response s β`). Write `ρ = λ / (r + b + d_e)`, `μ = b / ν`,
`(θ_E, ψ_E) = (1 - 1 / ρ - 1 / (μ ρ), 1 / (μ ρ))` and `h` for the vaccination incentive
`h(θ, ψ) = c_{v_1} + min {c̄_{v_2}, c_{v_2} / ψ} - p_I(θ) (c_{I_1} + c_{I_2} d_e θ)` of `utility`,
with `p_I(θ) = λ θ / (λ θ + ν)` and `c_{v_2} / 0` read as `∞`. If `μ ρ > μ + 1`,
`h(θ_E, ψ_E) < 0` and `β s(θ_E, ψ_E) > 1`, then `π(β)` is an ESS-AS (`IsESSAS`) at a state
whose infected and vaccinated fractions are `(θ_E, ψ_E)`.

Source: V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with
premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Section 5, the
remarks after Theorem 5, for `ρ > 1` and `h_m < 0` and the shapes `s = ψ`, `ψ (1 - ψ)` and `θ ψ`
of its families `F_C`, `F_R` and `V_{FC}^1`, with the thresholds `β > μ ρ`,
`β > (μ ρ)² / (μ ρ - 1)` and `β > (μ ρ)² / (μ ρ - 1 - μ)`, which are `β s(θ_E, ψ_E) > 1` for
these shapes. Not stated in the cited source: the statement for other shapes and without the
condition `h_m < 0` (`ρ > 1` follows from `μ ρ > μ + 1`). -/
theorem isESSAS_of_one_lt (P : Params) (C : Costs) (hlam : 0 < P.lam) (hr : 0 ≤ P.r)
    (hd : 0 ≤ P.d) (hbd : P.d < P.b) (hν : 0 < P.ν) (hde : P.de = 0) (hcv2 : 0 < C.cv2)
    (hcvBar : 0 < C.cvBar) {s : ℝ → ℝ → ℝ} (hs : Continuous (Function.uncurry s))
    (hμρ : mu P + 1 < mu P * rho P) (hh : incentive P C (thetaE P) (psiE P) < 0) {β : ℝ}
    (hβ : 1 < β * s (thetaE P) (psiE P)) :
    ∃ x, IsESSAS P C (response s β) x ∧ x 0 = thetaE P ∧ x 1 = psiE P := by
  obtain ⟨hb, hρ, hμ, -, -⟩ := std_facts hlam hr hd hbd hν hde
  have hθE := (thetaE_pos_iff hρ hμ).2 hμρ
  have hatt := endemicState_isAttractor hlam hr hd hbd hν hde zero_le_one hθE
    (q := response s β) (eventually_response_eq_one hs hβ)
  exact ⟨endemicState (P := P) 1, isESSAS_of_vaccinating hlam hr hd hbd hν hde hcv2 hcvBar hs
    hatt rfl rfl (min_eq_right hβ.le) hβ.ne' hθE hh, rfl, rfl⟩


/-- **The susceptible fraction at an endemic equilibrium with excess deaths.** For rates with
`λ > 0` and reals `θ ≠ 0` and `ψ`, if the `θ`-equation of the ODE vanishes,
`θ (φ λ - r - d_e - (b - d_e θ)) = 0` with `φ = 1 - θ - ψ` (the bracket of the first component of
`field`, which does not involve the response), then `φ = (r + b + d_e - d_e θ) / λ`. For
`d_e = 0` this is `φ = 1 / ρ`, with `ρ = λ / (r + b + d_e)`.

Source: V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with
premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Section 5, "With
excess deaths": the equilibrium `θ_E^{d_e} = 1 - 1 / ρ_e - λ ψ_E^{d_e} / (λ - d_e)` with
`ρ_e = (λ - d_e) / (r + b)` (Section 4), stated for `d_e > 0` and the response `q = 1`, which,
multiplied by `λ - d_e`, is `λ φ = r + b + d_e - d_e θ`. Not stated in the cited source: this form,
which needs no `λ ≠ d_e`, and the statement for `d_e ≤ 0`. -/
theorem endemic_susceptible_eq (P : Params) (hlam : 0 < P.lam) {θ ψ : ℝ} (hθ : θ ≠ 0)
    (h : θ * ((1 - θ - ψ) * P.lam - P.r - P.de - (P.b - P.de * θ)) = 0) :
    1 - θ - ψ = (P.r + P.b + P.de - P.de * θ) / P.lam := by
  rw [mul_eq_zero, or_iff_right hθ] at h
  rw [eq_div_iff hlam.ne']
  linarith

/-- **With excess deaths the endemic susceptible fraction is not `1 / ρ`.** For rates with
`λ > 0` and `d_e > 0`, and reals `θ ≠ 0` and `ψ`: the `θ`-equation
`θ (φ λ - r - d_e - (b - d_e θ)) = 0`, with `φ = 1 - θ - ψ`, holds iff
`φ = (r + b + d_e - d_e θ) / λ`, and this value differs from `1 / ρ = (r + b + d_e) / λ`, with
`ρ = λ / (r + b + d_e)`; for `d_e = 0`, `1 / ρ` is the susceptible fraction at the endemic
equilibria (`endemic_susceptible_eq`).

Derived here, not the source's: V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary
vaccination games with premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1
(2021), Section 5, give the zero (`endemic_susceptible_eq`), but neither its converse nor its
comparison with `1 / ρ`. -/
theorem endemic_susceptible_ne_inv_rho (P : Params) (hlam : 0 < P.lam) (hde : 0 < P.de)
    {θ ψ : ℝ} (hθ : θ ≠ 0) :
    (θ * ((1 - θ - ψ) * P.lam - P.r - P.de - (P.b - P.de * θ)) = 0 ↔
      1 - θ - ψ = (P.r + P.b + P.de - P.de * θ) / P.lam) ∧
    (P.r + P.b + P.de - P.de * θ) / P.lam ≠ 1 / rho P := by
  refine ⟨⟨endemic_susceptible_eq P hlam hθ, fun h => ?_⟩, ?_⟩
  · rw [eq_div_iff hlam.ne'] at h
    have : (1 - θ - ψ) * P.lam - P.r - P.de - (P.b - P.de * θ) = 0 := by linarith
    rw [this, mul_zero]
  · rw [rho, one_div_div]
    intro h
    rw [div_left_inj₀ hlam.ne'] at h
    have h' : P.de * θ = 0 := by linarith
    rcases mul_eq_zero.1 h' with h1 | h1
    · linarith
    · exact hθ h1

/-- **Evolutionarily stable responses in the premature-vaccine game.**
Let the rates satisfy `λ > 0`, `r, d ≥ 0`, `b > d` and `ν > 0`, and the costs `c_{v_1} ≥ 0` and
`c_{v_2}, c̄_{v_2} > 0`. Let `s` be a continuous shape with `s(θ, 0) = 0` for every `θ`, and let
the policy `π(β)` of its family have the response `q = min {β s, 1}` (`response s β`), whose
untruncated value is `q̃ = β s`; whatever `s`, `π(0)` is the non-vaccinating response `q = 0`.
Write `ρ = λ / (r + b + d_e)`, `μ = b / ν`, `p_I(θ) = λ θ / (λ θ + ν)`, `h` for the vaccination
incentive `h(θ, ψ) = c_{v_1} + min {c̄_{v_2}, c_{v_2} / ψ} - p_I(θ) (c_{I_1} + c_{I_2} d_e θ)` of
`utility` (with `c_{v_2} / 0` read as `∞`), `h_m = h(1 - 1 / ρ, 0)` and
`(θ_E, ψ_E) = (1 - 1 / ρ - 1 / (μ ρ), 1 / (μ ρ))`. Without excess deaths, `d_e = 0`:

1. `ρ = λ / (r + b)` and `h_m = c_{v_1} + c̄_{v_2} - p_I(1 - 1 / ρ) c_{I_1}`.
2. If `ρ < 1`, or `ρ > 1` and `h_m > 0`, then `π(0)` is an ESS-AS (`IsESSAS`) at some state.
3. If `ρ > 1` and `h_m < 0`, some policy `π(β)` with `β ≥ 0` is an ESS-AS at some state if and
   only if, for some `β* > 0`, `π(β*)` has an attractor (`IsAttractor`) whose infected and
   vaccinated fractions are `(θ_E, ψ_E)`, where `q = 1` but `q̃ = β* s(θ_E, ψ_E) ≠ 1`, and
   `μ ρ > μ + 1` and `h(θ_E, ψ_E) < 0`.
4. If `ρ > 1` and `h_m < 0`, every ESS-AS of a policy `π(β)` with `β ≥ 0` has `q = 1` at its
   state, whose infected and vaccinated fractions are `(θ_E, ψ_E)`, and `θ_E > 0`: everyone who
   reaches the facility vaccinates, and no ESS-AS eradicates the disease.
5. If `μ ρ < μ + 1` and `β s(0, 1 / (1 + μ)) > 1`, then `π(β)` has an attractor whose infected
   and vaccinated fractions are `(0, 1 / (1 + μ))`, at which the disease is eradicated. For the
   follow-the-crowd shape `s = ψ` the condition is `β > μ + 1`, which is `q̃(0, 1 - μ / β) > 1`,
   and implies `β > μ ρ`; for the free-riding shape `s = ψ (1 - ψ)` it is
   `β > (μ + 1)² / μ`, which is `q̃(0, 1 - √(μ / β)) > 1`, and implies `β > ρ² μ`.

The definitions of `IsAttractor` and `IsESSAS` coincide with the source's attractors and its
Definition 1 where its Appendix C, Lemma 6 (p. 26) applies (`ρ > 1` and `q̃ ≠ 1` at the attractor),
and for `β = 0` with `ρ < 1`, which the proof of its Lemma 1 (Appendix C) covers by arguing as in
Lemma 6: there the attractor of the population with mutants near a given attractor is unique, and
since a unique best response is `0` with `h > 0` or `1` with `h < 0`, the condition on mutants
follows from the first one by continuity of `h`; in the cases of items 2–4 the response is
constant near the attractor, where these facts hold by computation. The positive attractors are
exponentially stable in a full neighbourhood (Lyapunov's indirect method), so their restriction to
the solutions that start in the state region costs nothing.

Source: V. Singh, K. Agarwal, Shubham and V. Kavitha, "Evolutionary vaccination games with
premature vaccines to combat ongoing deadly pandemic", arXiv:2109.06008v1 (2021), Section 5:
Eq. (12) (the formula for `h_m` in item 1), Lemma 1 (item 2), Theorem 5 (item 3) and its proof
(item 4: an ESS-AS has `q* = 1` and the attractor `(θ_E, ψ_E)`, and `θ_E > 0` iff
`μ ρ > μ + 1`), for the families `F_C`, `F_R` and `V_{FC}^1` of its Section 2 (`s = ψ`,
`ψ (1 - ψ)` and `θ ψ`), with proofs that rest on the attractors of Section 4 (Theorems 2–4,
Tables 1–3) and on Appendix C, Lemma 6 (p. 26); Section 4, Theorem 2 with Table 1 and Theorem 3
with Table 2 (item 5 for `s = ψ` and `s = ψ (1 - ψ)` and `ρ > 1`: the attractor `(0, 1 / (μ + 1))`
when `μ ρ < μ + 1`). The source assumes `λ > 0` and `b > d + d_e` (Section 2); the other sign
conditions are implicit in its rates and costs. Not stated in the cited source: items 2–5 for
other shapes and item 5 for `ρ ≤ 1`. Standard; not stated in the cited source: the formula for
`ρ` in item 1. The source's Section 5 also gives the zero of the `θ`-equation with excess deaths
(`endemic_susceptible_eq`). -/
theorem essas_classification (P : Params) (C : Costs) (hlam : 0 < P.lam) (hr : 0 ≤ P.r)
    (hd : 0 ≤ P.d) (hbd : P.d < P.b) (hν : 0 < P.ν) (hcv1 : 0 ≤ C.cv1) (hcv2 : 0 < C.cv2)
    (hcvBar : 0 < C.cvBar) (s : ℝ → ℝ → ℝ) (hs : Continuous (Function.uncurry s))
    (hs0 : ∀ θ, s θ 0 = 0) (hde : P.de = 0) :
    (rho P = P.lam / (P.r + P.b) ∧
      hm P C = C.cv1 + C.cvBar - infectionRisk P (1 - 1 / rho P) * C.cI1) ∧
    (rho P < 1 ∨ 1 < rho P ∧ 0 < hm P C → ∃ x, IsESSAS P C (response s 0) x) ∧
    (1 < rho P → hm P C < 0 →
      ((∃ β, 0 ≤ β ∧ ∃ x, IsESSAS P C (response s β) x) ↔
        ∃ β, 0 < β ∧ ∃ x, IsAttractor P (response s β) x ∧ x 0 = thetaE P ∧
          x 1 = psiE P ∧ response s β (thetaE P) (psiE P) = 1 ∧
          β * s (thetaE P) (psiE P) ≠ 1 ∧ mu P + 1 < mu P * rho P ∧
          incentive P C (thetaE P) (psiE P) < 0) ∧
      ∀ β, 0 ≤ β → ∀ x, IsESSAS P C (response s β) x →
        response s β (x 0) (x 1) = 1 ∧ x 0 = thetaE P ∧ x 1 = psiE P ∧ 0 < thetaE P) ∧
    (mu P * rho P < mu P + 1 → ∀ β, 1 < β * s 0 (1 / (1 + mu P)) →
      ∃ x, IsAttractor P (response s β) x ∧ x 0 = 0 ∧ x 1 = 1 / (1 + mu P)) := by
  obtain ⟨hb, hρ, hμ, -, -⟩ := std_facts hlam hr hd hbd hν hde
  refine ⟨⟨by simp [rho, hde], by simp [hm, incentive, sideEffectCost, infectionCost, hde]⟩,
    ?_, fun hρ1 hm0 => ⟨⟨?_, ?_⟩, ?_⟩,
    fun hμρ β hβ => exists_eradicating_attractor hlam hr hd hbd hν hde hs hμρ hβ⟩
  · rintro (hρ1 | ⟨hρ1, hm0⟩)
    · exact ⟨_, isESSAS_zero_of_rho_lt_one hlam hr hd hbd hν hde hcv1 hcv2 hcvBar s hρ1⟩
    · exact ⟨_, isESSAS_zero_of_hm_pos hlam hr hd hbd hν hde hcv2 hcvBar s hρ1 hm0⟩
  · rintro ⟨β, hβ, x, hx⟩
    exact exists_vaccinating_of_isESSAS hlam hr hd hbd hν hde hcv1 hcv2 hcvBar hs hs0 hρ1 hm0
      hβ hx
  · rintro ⟨β, hβ, x, hx, hx0, hx1, hq1, hβs, hμρ, hh⟩
    exact ⟨β, hβ.le, x, isESSAS_of_vaccinating hlam hr hd hbd hν hde hcv2 hcvBar hs hx hx0 hx1
      hq1 hβs ((thetaE_pos_iff hρ hμ).2 hμρ) hh⟩
  · intro β _ x hx
    obtain ⟨hq1, hx0, hx1, hθE, -⟩ :=
      vaccinating_of_isESSAS hlam hr hd hbd hν hde hcv1 hcv2 hcvBar hs0 hρ1 hm0 hx
    exact ⟨hq1, hx0, hx1, hθE⟩

end Domains.Biology.Epidemiology.PrematureVaccineESS
