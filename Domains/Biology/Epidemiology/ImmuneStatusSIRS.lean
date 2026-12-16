/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# SIRS model structured by continuous immune status

Barbarossa and Röst (2015) follow susceptible hosts `S(t)`, infective hosts `I(t)` and immune
hosts with density `r(t, z)` over an immune status `z ∈ [z_m, z_M]`. Immunity wanes
deterministically at speed `g(z) > 0` (the status of an immune host decreases along
`ż = -g(z)`), hosts reaching `z_m` return to `S`, recovered hosts enter at the maximal status
`z_M`, and a contact with an infective moves an immune host from status `v` to a status `z ≥ v`.
With total population `N = S + I + ∫ r dz`, birth rate `b(N)`, death rate `d`, transmission rate
`β`, recovery rate `γ` and disease-induced death rate `d_I`, model (M1) of the source is

  `S' = b(N) - β S I / N - d S + g(z_m) r(t, z_m)`,
  `I' = β S I / N - (γ + d + d_I) I`,
  `∂_t r - ∂_z (g r) = -d r + β (I / N) (∫_{z_m}^{z} p(z, v) r(t, v) dv - r(t, z))`,
  `g(z_M) r(t, z_M) = γ I + β (I / N) ∫_{z_m}^{z_M} p(z_M, v) r(t, v) dv`.

## The boosting kernel

The source writes the boosting law `p(z, v)` as a combination of a density and Dirac masses: an
atom at `z_M` (boosting to maximal immunity), whose mass is the coefficient `p(z_M, v)` of the
boundary condition, a density on `(v, z_M)`, and an atom at `z = v` (no change). Here, as in the
displayed equations, `p` is a real function: `p(z, v)` for `z < z_M` is the density of a boost from
`v` to `z`, and the value `p(z_M, v)` is the probability of a boost from `v` to `z_M`. The atom at
`z = v` is left out, as in the equations, where every boosting contact removes the host from its
status (the loss term `-r(t, z)`). `BoostingKernel` asks that a boost from `v` lands somewhere:
`p(z_M, v) + ∫_v^{z_M} p(z, v) dz = 1`. With it the boosting terms cancel in the source's
balance of the total immune population (Section 2.3, equations (5) and (6)), which then satisfies
`R' = γ I - g(z_m) r(t, z_m) - d R`. Only values `p(z, v)` with `v ≤ z` are read.

## Weak solutions

The source's Theorem 1 states a classical solution of its abstract Cauchy problem; the result its
proof relies on (Pazy 1983, Theorem 6.1.5) gives one for initial data in the domain of the
generator, and the source notes that the Lipschitz continuity of the nonlinear part gives a unique
mild solution.
Solutions are taken here in the weak sense (`IsWeakSolution`): `S` and `I` satisfy the integrated
equations, `t ↦ r(t, ·)` is continuous into `L¹(z_m, z_M)`, and for every `C¹` test function `f`,
writing `B(t)` for the boundary inflow `γ I + β (I / N) ∫ p(z_M, v) r(t, v) dv` and `Λ(t)` for
the outflow at `z_m`,

  `∫ f r(t) = ∫ f r(0) + ∫_0^t (B f(z_M) - Λ f(z_m) - ∫ g f' r - d ∫ f r
                + β (I / N) ∫ f (∫_{z_m}^{z} p(z, v) r(v) dv - r)) ds`,

the weak form of the equation for `r` with the boundary inflow `B` at `z_M` and the outflow `Λ`
at `z_m`, where `Λ` also takes the place of the term `g(z_m) r(t, z_m)` in the equation for `S`.
The test function `1` determines the integrals `∫_0^t Λ`
(`IsWeakSolutionWithOutflow.integral_outflow_eq`).

## Conventions

* Time is `t : ℝ` and the status `z : ℝ`; only `t ≥ 0` and `z ∈ [z_m, z_M]` are read. The
  integrals over the status are interval integrals from `z_m` to `z_M`.
* The integrals in the definitions are those of the source, which presuppose that they exist:
  `IsWeakSolution` asks the time integrands to be interval integrable, as Lean reads the integral
  of a non-integrable function as `0`.
* The state space of the source is `ℝ × ℝ × L¹(z_m, z_M)` without `0`, with the norm
  `|S| + |I| + ∫ |r|`; `distDiseaseFree` is the distance from `(N*, 0, 0)` in that norm. A weak
  solution has a positive total population at every time, so that the incidence `β S I / N` is
  defined.

## Main definitions

* `Parameters`: `z_m`, `z_M`, `β`, `γ`, `d`, `d_I`, `b`, `g` and `p`.
* `BirthRate`, `WaningSpeed`, `BoostingKernel`, `Parameters.Assumptions`: the source's
  Assumptions 1–3, the boosting kernel and the signs of the rates.
* `totalPopulation`, `boostGain`, `boostToMax`, `boundaryInflow`, `susceptibleRate`,
  `infectiveRate`, `immuneRate`: the terms of the model.
* `IsWeakSolutionWithOutflow`, `IsWeakSolution`, `IsEquilibrium`, `IsNonneg`.
* `R0 = β / (γ + d + d_I)`, `tildeR0 = β / (γ + d)`.
* `distDiseaseFree`, `IsStableDiseaseFree`, `IsGloballyAsymptoticallyStableDiseaseFree`.
* `GeneralBoostParameters` and its namespace: the separate model with maximal, interior and
  no-boost components.

## References

* M. V. Barbarossa and G. Röst, *Immuno-epidemiology of a population structured by immune
  status: a mathematical study of waning immunity and immune system boosting*, J. Math. Biol.
  71 (2015), 1737–1770, doi:10.1007/s00285-015-0880-5, Section 2 (model (M1), Assumptions 1–3),
  Section 3 and Section 4; preprint arXiv:1411.3195.
* J. M. Ball, *Strongly continuous semigroups, weak solutions, and the variation of constants
  formula*, Proc. Amer. Math. Soc. 63 (1977), 370–373.
* A. Pazy, *Semigroups of linear operators and applications to partial differential equations*,
  Springer (1983), Section 6.1.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace Domains.Biology.Epidemiology.ImmuneStatusSIRS

/-- The parameters of the immune-status-structured SIRS model (M1) of Barbarossa and Röst
(2015): the minimal and maximal immune status `zmin < zmax`, the transmission rate `β`, the
recovery rate `γ`, the natural death rate `d`, the disease-induced death rate `dI`, the birth
rate `b(N)` as a function of the total population `N`, the waning speed `g(z)` of the immune
status and the boosting kernel `p(z, v)` (see the module docstring for how `p` is read). The
assumptions on them are `Parameters.Assumptions`. -/
structure Parameters where
  /-- The minimal immune status `z_m`, at which immune hosts become susceptible. -/
  zmin : ℝ
  /-- The maximal immune status `z_M`, at which recovered hosts enter. -/
  zmax : ℝ
  /-- The transmission rate `β`. -/
  β : ℝ
  /-- The recovery rate `γ`. -/
  γ : ℝ
  /-- The natural death rate `d`. -/
  d : ℝ
  /-- The disease-induced death rate `d_I`. -/
  dI : ℝ
  /-- The birth rate `b(N)`. -/
  b : ℝ → ℝ
  /-- The waning speed `g(z)` of the immune status. -/
  g : ℝ → ℝ
  /-- The boosting kernel: `p z v` for `z < zmax` is the density of a boost from status `v` to
  status `z`, and `p zmax v` the probability of a boost from `v` to `zmax`. -/
  p : ℝ → ℝ → ℝ

/-- **Birth rate** (Assumptions 1 and 2 of Barbarossa and Röst 2015), for a death rate `d` and a
population size `Nstar`: `b` is `C¹` on `[0, ∞)`, takes values in `[0, b₊]` there for some
`0 < b₊ < ∞`, and `b(0) = 0`; `Nstar > 0`, `b(N) > d N` for `0 < N < Nstar`, `b(N) < d N` for
`N > Nstar`, and `b'(Nstar) < d`. -/
structure BirthRate (b : ℝ → ℝ) (d Nstar : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 b (Ici 0)
  nonneg : ∀ N, 0 ≤ N → 0 ≤ b N
  bounded : ∃ bplus : ℝ, 0 < bplus ∧ ∀ N, 0 ≤ N → b N ≤ bplus
  map_zero : b 0 = 0
  Nstar_pos : 0 < Nstar
  lt_of_lt : ∀ N, 0 < N → N < Nstar → d * N < b N
  lt_of_gt : ∀ N, Nstar < N → b N < d * N
  deriv_lt : deriv b Nstar < d

/-- **Waning speed** (Assumption 3 of Barbarossa and Röst 2015): `g` is `C¹` on `[zmin, zmax]`
and positive there. -/
structure WaningSpeed (g : ℝ → ℝ) (zmin zmax : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 g (Icc zmin zmax)
  pos : ∀ z ∈ Icc zmin zmax, 0 < g z

/-- **Boosting kernel** on `[zmin, zmax]`, read as in the module docstring: `0 ≤ p z v ≤ 1` for
`zmin ≤ v ≤ z ≤ zmax`; `(z, v) ↦ p z v` is continuous on `{zmin ≤ v ≤ z < zmax}` (the density of
the boosts below `zmax`); `v ↦ p zmax v` (the probability of a boost to `zmax`, the source's
`c_max`) is `C¹` on `[zmin, zmax]`; and `p zmax v + ∫_v^{zmax} p z v dz = 1` for
`v ∈ [zmin, zmax]`. -/
structure BoostingKernel (p : ℝ → ℝ → ℝ) (zmin zmax : ℝ) : Prop where
  nonneg : ∀ z v, zmin ≤ v → v ≤ z → z ≤ zmax → 0 ≤ p z v
  -- The source's `p ∈ [0, 1]` (Section 2.2). For the density below `zmax` the bound depends on
  -- the unit of the immune status `z`.
  le_one : ∀ z v, zmin ≤ v → v ≤ z → z ≤ zmax → p z v ≤ 1
  continuousOn_density :
    ContinuousOn (Function.uncurry p) {x : ℝ × ℝ | zmin ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 < zmax}
  -- The source takes `c_max` and the probability `c₀` of a boost below `zmax` continuously
  -- differentiable (Section 2.2). With `total`, `c₀ = 1 - p zmax`, so `c₀` is `C¹` as well.
  contDiffOn_toMax : ContDiffOn ℝ 1 (p zmax) (Icc zmin zmax)
  total : ∀ v ∈ Icc zmin zmax, p zmax v + ∫ z in v..zmax, p z v = 1

/-- **Assumptions of model (M1)** (Barbarossa and Röst 2015, Section 2 and Theorem 1), with
`Nstar` the population size of Assumption 2: `zmin < zmax`, `β ≥ 0`, `γ > 0`, `d > 0`, `dI ≥ 0`,
`b` satisfies `BirthRate b d Nstar`, `g` satisfies `WaningSpeed g zmin zmax`, and `p` satisfies
`BoostingKernel p zmin zmax`. -/
structure Parameters.Assumptions (P : Parameters) (Nstar : ℝ) : Prop where
  zmin_lt_zmax : P.zmin < P.zmax
  β_nonneg : 0 ≤ P.β
  γ_pos : 0 < P.γ
  d_pos : 0 < P.d
  dI_nonneg : 0 ≤ P.dI
  birthRate : BirthRate P.b P.d Nstar
  waningSpeed : WaningSpeed P.g P.zmin P.zmax
  boostingKernel : BoostingKernel P.p P.zmin P.zmax

variable (P : Parameters)

/-- The total population `N = S + I + ∫_{zmin}^{zmax} r(z) dz` of a state `(S, I, r)`. -/
noncomputable def totalPopulation (S I : ℝ) (r : ℝ → ℝ) : ℝ :=
  S + I + ∫ z in P.zmin..P.zmax, r z

/-- The boosting gain `∫_{zmin}^{z} p(z, v) r(v) dv` at status `z`: the density of the immune
hosts that a contact with an infective moves to status `z`, per unit of the contact rate. -/
noncomputable def boostGain (r : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ v in P.zmin..z, P.p z v * r v

/-- The boosts to maximal immunity, `∫_{zmin}^{zmax} p(zmax, v) r(v) dv`, per unit of the
contact rate. -/
noncomputable def boostToMax (r : ℝ → ℝ) : ℝ :=
  ∫ v in P.zmin..P.zmax, P.p P.zmax v * r v

/-- The boundary inflow `g(zmax) r(t, zmax) = γ I + β (I / N) ∫ p(zmax, v) r(v) dv` of a state
`(S, I, r)`, with `N = totalPopulation P S I r`: recovered hosts and hosts boosted to maximal
immunity. -/
noncomputable def boundaryInflow (S I : ℝ) (r : ℝ → ℝ) : ℝ :=
  P.γ * I + P.β * (I / totalPopulation P S I r) * boostToMax P r

/-- The right-hand side `b(N) - β S I / N - d S + Λ` of the equation for `S` at a state
`(S, I, r)`, with `N = totalPopulation P S I r` and `Λ` the outflow of immune hosts at `zmin`. -/
noncomputable def susceptibleRate (S I : ℝ) (r : ℝ → ℝ) (Λ : ℝ) : ℝ :=
  P.b (totalPopulation P S I r) - P.β * S * I / totalPopulation P S I r - P.d * S + Λ

/-- The right-hand side `β S I / N - (γ + d + dI) I` of the equation for `I` at a state
`(S, I, r)`, with `N = totalPopulation P S I r`. -/
noncomputable def infectiveRate (S I : ℝ) (r : ℝ → ℝ) : ℝ :=
  P.β * S * I / totalPopulation P S I r - (P.γ + P.d + P.dI) * I

/-- The right-hand side of the weak form of the equation for `r`, at a state `(S, I, r)` with
outflow `Λ` at `zmin` and test function `f`:
`B f(zmax) - Λ f(zmin) - ∫ g f' r - d ∫ f r + β (I / N) ∫ f(z) (G(z) - r(z)) dz`, with
`G(z) = ∫_{zmin}^{z} p(z, v) r(v) dv` (`boostGain`), `B = boundaryInflow P S I r` and
`N = totalPopulation P S I r`. For `f = 1` and `Λ = g(zmin) r(zmin)` it is the right-hand side of
the equation (5) for `R'` in Barbarossa and Röst (2015), Section 2.3. -/
noncomputable def immuneRate (S I : ℝ) (r : ℝ → ℝ) (Λ : ℝ) (f : ℝ → ℝ) : ℝ :=
  boundaryInflow P S I r * f P.zmax - Λ * f P.zmin -
      (∫ z in P.zmin..P.zmax, P.g z * deriv f z * r z) - P.d * (∫ z in P.zmin..P.zmax, f z * r z) +
    P.β * (I / totalPopulation P S I r) *
      ∫ z in P.zmin..P.zmax, f z * (boostGain P r z - r z)

/-- A **weak solution with outflow** `Λ` of model (M1) on `[0, ∞)`: susceptibles `S(t)`,
infectives `I(t)` and immune density `r(t, z)` such that, for `t ≥ 0`,
* `r(t, ·)` is integrable on `[zmin, zmax]` and `t ↦ r(t, ·)` is continuous into
  `L¹(zmin, zmax)` on `[0, ∞)`; `S` and `I` are continuous on `[0, ∞)`;
* the total population `N(t) = S(t) + I(t) + ∫ r(t, ·)` is positive;
* `Λ` is integrable on `[0, t]`, and `S(t) = S(0) + ∫_0^t (b(N) - β S I / N - d S + Λ) ds` and
  `I(t) = I(0) + ∫_0^t (β S I / N - (γ + d + dI) I) ds`, the integrands being integrable;
* for every `C¹` test function `f`,
  `∫ f r(t) = ∫ f r(0) + ∫_0^t immuneRate P (S s) (I s) (r s) (Λ s) f ds`, the integrand being
  integrable on `[0, t]`.
Values at `t < 0`, and of `r(t, z)` for `z ∉ [zmin, zmax]`, are not read. -/
structure IsWeakSolutionWithOutflow (S I : ℝ → ℝ) (r : ℝ → ℝ → ℝ) (Λ : ℝ → ℝ) : Prop where
  integrableOn : ∀ t, 0 ≤ t → IntegrableOn (r t) (Icc P.zmin P.zmax)
  tendsto_l1 : ∀ t, 0 ≤ t →
    Tendsto (fun s => ∫ z in P.zmin..P.zmax, |r s z - r t z|) (𝓝[Ici 0] t) (𝓝 0)
  continuousOn_S : ContinuousOn S (Ici 0)
  continuousOn_I : ContinuousOn I (Ici 0)
  totalPopulation_pos : ∀ t, 0 ≤ t → 0 < totalPopulation P (S t) (I t) (r t)
  intervalIntegrable_outflow : ∀ t, 0 ≤ t → IntervalIntegrable Λ volume 0 t
  susceptible : ∀ t, 0 ≤ t →
    IntervalIntegrable (fun s => susceptibleRate P (S s) (I s) (r s) (Λ s)) volume 0 t ∧
      S t = S 0 + ∫ s in (0 : ℝ)..t, susceptibleRate P (S s) (I s) (r s) (Λ s)
  infective : ∀ t, 0 ≤ t →
    IntervalIntegrable (fun s => infectiveRate P (S s) (I s) (r s)) volume 0 t ∧
      I t = I 0 + ∫ s in (0 : ℝ)..t, infectiveRate P (S s) (I s) (r s)
  immune : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → ∀ t, 0 ≤ t →
    IntervalIntegrable (fun s => immuneRate P (S s) (I s) (r s) (Λ s) f) volume 0 t ∧
      ∫ z in P.zmin..P.zmax, f z * r t z =
        (∫ z in P.zmin..P.zmax, f z * r 0 z) +
          ∫ s in (0 : ℝ)..t, immuneRate P (S s) (I s) (r s) (Λ s) f

/-- A **weak solution** of model (M1) on `[0, ∞)`: `IsWeakSolutionWithOutflow P S I r Λ` for some
outflow `Λ` of immune hosts at `zmin`. -/
def IsWeakSolution (S I : ℝ → ℝ) (r : ℝ → ℝ → ℝ) : Prop :=
  ∃ Λ : ℝ → ℝ, IsWeakSolutionWithOutflow P S I r Λ

/-- An **equilibrium** (stationary solution) `(S, I, r)` of model (M1): the constant-in-time
triple is a weak solution. -/
def IsEquilibrium (S I : ℝ) (r : ℝ → ℝ) : Prop :=
  IsWeakSolution P (fun _ => S) (fun _ => I) (fun _ => r)

/-- A state `(S, I, r)` lies in the **nonnegative cone**: `S ≥ 0`, `I ≥ 0` and `r ≥ 0` almost
everywhere on `[zmin, zmax]`. -/
def IsNonneg (S I : ℝ) (r : ℝ → ℝ) : Prop :=
  0 ≤ S ∧ 0 ≤ I ∧ ∀ᵐ z ∂volume.restrict (Icc P.zmin P.zmax), 0 ≤ r z

/-- The basic reproduction number `R₀ = β / (γ + d + dI)` of model (M1). -/
noncomputable def R0 : ℝ :=
  P.β / (P.γ + P.d + P.dI)

/-- The threshold `R̃₀ = β / (γ + d)` of model (M1) (Barbarossa and Röst 2015, Section 4). -/
noncomputable def tildeR0 : ℝ :=
  P.β / (P.γ + P.d)

/-- The distance `|S - Nstar| + |I| + ∫_{zmin}^{zmax} |r(z)| dz` of a state `(S, I, r)` from the
disease-free state `(Nstar, 0, 0)`, in the norm of the source's state space. -/
noncomputable def distDiseaseFree (Nstar S I : ℝ) (r : ℝ → ℝ) : ℝ :=
  |S - Nstar| + |I| + ∫ z in P.zmin..P.zmax, |r z|

/-- **Stability of the disease-free state** `(Nstar, 0, 0)` for the weak solutions of model (M1)
with initial state in the nonnegative cone: for every `ε > 0` there is `δ > 0` such that every
such solution starting within `δ` of `(Nstar, 0, 0)` (in `distDiseaseFree`) stays within `ε` of it
at all times `t ≥ 0`. -/
def IsStableDiseaseFree (Nstar : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (S I : ℝ → ℝ) (r : ℝ → ℝ → ℝ), IsWeakSolution P S I r →
    IsNonneg P (S 0) (I 0) (r 0) → distDiseaseFree P Nstar (S 0) (I 0) (r 0) < δ →
      ∀ t, 0 ≤ t → distDiseaseFree P Nstar (S t) (I t) (r t) < ε

/-- **Global asymptotic stability of the disease-free state** `(Nstar, 0, 0)` for the weak
solutions of model (M1) with initial state in the nonnegative cone: it is stable
(`IsStableDiseaseFree`), and every such solution tends to it, `distDiseaseFree → 0` as
`t → ∞`. -/
def IsGloballyAsymptoticallyStableDiseaseFree (Nstar : ℝ) : Prop :=
  IsStableDiseaseFree P Nstar ∧
    ∀ (S I : ℝ → ℝ) (r : ℝ → ℝ → ℝ), IsWeakSolution P S I r → IsNonneg P (S 0) (I 0) (r 0) →
      Tendsto (fun t => distDiseaseFree P Nstar (S t) (I t) (r t)) atTop (𝓝 0)

/-! ### Basic facts -/

-- `R₀ ≤ R̃₀` (Barbarossa and Röst 2015, Section 4), for `β ≥ 0`, `γ + d > 0` and `dI ≥ 0`.
theorem R0_le_tildeR0 (hβ : 0 ≤ P.β) (hγd : 0 < P.γ + P.d) (hdI : 0 ≤ P.dI) :
    R0 P ≤ tildeR0 P := by
  unfold R0 tildeR0
  exact div_le_div_of_nonneg_left hβ hγd (by linarith)

-- For a non-lethal disease (`dI = 0`) the two thresholds coincide.
theorem R0_eq_tildeR0_of_dI_eq_zero (hdI : P.dI = 0) : R0 P = tildeR0 P := by
  simp [R0, tildeR0, hdI]

-- At the population size of Assumption 2, births balance deaths: `b(Nstar) = d Nstar`.
theorem BirthRate.map_Nstar {b : ℝ → ℝ} {d Nstar : ℝ} (hb : BirthRate b d Nstar) :
    b Nstar = d * Nstar := by
  have hcont : ContinuousAt b Nstar :=
    (hb.contDiffOn.continuousOn.mono subset_rfl).continuousAt (Ici_mem_nhds hb.Nstar_pos)
  have hlin : Continuous fun N => d * N := continuous_const.mul continuous_id
  apply le_antisymm
  · -- From the right: `b N < d N` for `N > Nstar`.
    have hlim : Tendsto (fun N => d * N - b N) (𝓝[>] Nstar) (𝓝 (d * Nstar - b Nstar)) :=
      ((hlin.continuousAt.sub hcont).mono_left nhdsWithin_le_nhds)
    have hev : ∀ᶠ N in 𝓝[>] Nstar, 0 ≤ d * N - b N := by
      filter_upwards [self_mem_nhdsWithin] with N hN
      exact sub_nonneg.2 (hb.lt_of_gt N hN).le
    have := ge_of_tendsto hlim hev
    linarith
  · -- From the left: `d N < b N` for `N ∈ (0, Nstar)`.
    have hlim : Tendsto (fun N => b N - d * N) (𝓝[<] Nstar) (𝓝 (b Nstar - d * Nstar)) :=
      ((hcont.sub hlin.continuousAt).mono_left nhdsWithin_le_nhds)
    have hev : ∀ᶠ N in 𝓝[<] Nstar, 0 ≤ b N - d * N := by
      filter_upwards [Ioo_mem_nhdsLT hb.Nstar_pos] with N hN
      exact sub_nonneg.2 (hb.lt_of_lt N hN.1 hN.2).le
    have := ge_of_tendsto hlim hev
    linarith

-- The disease-free state `(Nstar, 0, 0)` is an equilibrium when `Nstar > 0` and
-- `b(Nstar) = d Nstar` (with outflow `Λ = 0`).
theorem isEquilibrium_diseaseFree {Nstar : ℝ} (hN : 0 < Nstar) (hb : P.b Nstar = P.d * Nstar) :
    IsEquilibrium P Nstar 0 0 := by
  refine ⟨fun _ => 0, ?_⟩
  have htot : totalPopulation P Nstar 0 (0 : ℝ → ℝ) = Nstar := by
    simp [totalPopulation]
  refine
    { integrableOn := fun t _ => integrableOn_zero
      tendsto_l1 := fun t _ => by simpa using tendsto_const_nhds
      continuousOn_S := continuousOn_const
      continuousOn_I := continuousOn_const
      totalPopulation_pos := fun t _ => by rw [htot]; exact hN
      intervalIntegrable_outflow := fun t _ => intervalIntegrable_const
      susceptible := fun t _ => ?_
      infective := fun t _ => ?_
      immune := fun f _ t _ => ?_ }
  · have h0 : susceptibleRate P Nstar 0 (0 : ℝ → ℝ) 0 = 0 := by
      simp [susceptibleRate, htot, hb]
    simp only [h0]
    exact ⟨intervalIntegrable_const, by simp⟩
  · have h0 : infectiveRate P Nstar 0 (0 : ℝ → ℝ) = 0 := by
      simp [infectiveRate]
    simp only [h0]
    exact ⟨intervalIntegrable_const, by simp⟩
  · have h0 : immuneRate P Nstar 0 (0 : ℝ → ℝ) 0 f = 0 := by
      simp [immuneRate, boundaryInflow, boostGain, boostToMax]
    simp only [h0]
    exact ⟨intervalIntegrable_const, by simp⟩

-- The disease-free state is at distance `0` from itself.
@[simp]
theorem distDiseaseFree_self (Nstar : ℝ) : distDiseaseFree P Nstar Nstar 0 0 = 0 := by
  simp [distDiseaseFree]

-- The rate `immuneRate` depends on the outflow `Λ` only through the term `-Λ f(zmin)`.
theorem immuneRate_eq_sub (S I : ℝ) (r : ℝ → ℝ) (Λ : ℝ) (f : ℝ → ℝ) :
    immuneRate P S I r Λ f = immuneRate P S I r 0 f - Λ * f P.zmin := by
  simp only [immuneRate]
  ring

-- The test function `1` determines the integrals of the outflow: two outflows of the same weak
-- solution `(S, I, r)` have the same integral over `[0, t]` for every `t ≥ 0`.
theorem IsWeakSolutionWithOutflow.integral_outflow_eq {S I : ℝ → ℝ} {r : ℝ → ℝ → ℝ}
    {Λ₁ Λ₂ : ℝ → ℝ} (h₁ : IsWeakSolutionWithOutflow P S I r Λ₁)
    (h₂ : IsWeakSolutionWithOutflow P S I r Λ₂) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Λ₁ s = ∫ s in (0 : ℝ)..t, Λ₂ s := by
  set A : ℝ → ℝ := fun s => immuneRate P (S s) (I s) (r s) 0 (fun _ => 1) with hA_def
  have key : ∀ Λ : ℝ → ℝ, (fun s => immuneRate P (S s) (I s) (r s) (Λ s) (fun _ => 1)) =
      fun s => A s - Λ s := by
    intro Λ
    funext s
    rw [immuneRate_eq_sub, mul_one]
  obtain ⟨hi₁, he₁⟩ := h₁.immune (fun _ => 1) contDiff_const t ht
  obtain ⟨hi₂, he₂⟩ := h₂.immune (fun _ => 1) contDiff_const t ht
  rw [key] at hi₁ hi₂ he₁ he₂
  have hΛ₁ := h₁.intervalIntegrable_outflow t ht
  have hΛ₂ := h₂.intervalIntegrable_outflow t ht
  have hA : IntervalIntegrable A volume 0 t := by
    simpa using hi₁.add hΛ₁
  rw [intervalIntegral.integral_sub hA hΛ₁] at he₁
  rw [intervalIntegral.integral_sub hA hΛ₂] at he₂
  linarith

/-! ### General measure-valued boost law -/

/-- **Parameters of the general boost model.** The inherited `Parameters` fields supply the status
endpoints and demographic and epidemiological data. The boost law is specified separately by
`cmax`, `c0`, and `p0`; the inherited kernel `p` is not used by the general-model definitions below.

Source: [Barbarossa and Röst, *Immuno-epidemiology of a population structured by immune status*
(arXiv:1411.3195v1, §2.2, decomposition of `p`)][barbarossa2014immuno]. -/
structure GeneralBoostParameters extends Parameters where
  /-- The probability `c_max(v)` of a boost from status `v` to `zmax`. -/
  cmax : ℝ → ℝ
  /-- The probability `c₀(v)` of a boost from status `v` into `(v, zmax)`. -/
  c0 : ℝ → ℝ
  /-- Conditional on an interior boost, its probability density `p₀(z, v)`. -/
  p0 : ℝ → ℝ → ℝ

namespace GeneralBoostParameters

/-- **The no-boost probability.** `c₁(v) = 1 - c_max(v) - c₀(v)` is the mass that stays at immune
status `v` after contact with an infective.

Source: [Barbarossa and Röst, *Immuno-epidemiology of a population structured by immune status*
(arXiv:1411.3195v1, §2.2, definition of `c₁`)][barbarossa2014immuno]. -/
def c1 (P : GeneralBoostParameters) (v : ℝ) : ℝ :=
  1 - P.cmax v - P.c0 v

/-- **General boosting law.**
`c_max(v) δ_{zmax} + c₀(v) p₀(·, v) + c₁(v) δ_v`: on `[zmin, zmax]`, `cmax` and
`c0` are nonnegative `C¹` functions with sum at most one. On
`zmin ≤ v < z < zmax`, `p0` is nonnegative; for every `v ∈ [zmin, zmax)`, the function
`p0(·, v)` is continuous on `(v, zmax)`, interval-integrable there, and has total mass one. The
uncurried density is a.e. strongly measurable on the triangular support, an explicit formalization
condition for the iterated integrals. The endpoint condition `c0(zmax) = 0` is derived here from the
support and total-mass-one condition.

Source: [Barbarossa and Röst, *Immuno-epidemiology of a population structured by immune status*
(arXiv:1411.3195v1, §2.2, decomposition and normalization of `p`)][barbarossa2014immuno]. -/
structure IsBoostingLaw (P : GeneralBoostParameters) : Prop where
  cmax_nonneg : ∀ v ∈ Icc P.zmin P.zmax, 0 ≤ P.cmax v
  c0_nonneg : ∀ v ∈ Icc P.zmin P.zmax, 0 ≤ P.c0 v
  sum_le_one : ∀ v ∈ Icc P.zmin P.zmax, P.cmax v + P.c0 v ≤ 1
  contDiffOn_cmax : ContDiffOn ℝ 1 P.cmax (Icc P.zmin P.zmax)
  contDiffOn_c0 : ContDiffOn ℝ 1 P.c0 (Icc P.zmin P.zmax)
  c0_at_max : P.c0 P.zmax = 0
  p0_nonneg : ∀ z v, P.zmin ≤ v → v < z → z < P.zmax → 0 ≤ P.p0 z v
  p0_continuous : ∀ v ∈ Ico P.zmin P.zmax,
    ContinuousOn (fun z => P.p0 z v) (Ioo v P.zmax)
  p0_aestronglyMeasurable : AEStronglyMeasurable (Function.uncurry P.p0)
    (volume.restrict {x : ℝ × ℝ | P.zmin ≤ x.2 ∧ x.2 < x.1 ∧ x.1 < P.zmax})
  p0_integrable : ∀ v ∈ Ico P.zmin P.zmax,
    IntervalIntegrable (fun z => P.p0 z v) volume v P.zmax
  p0_total : ∀ v ∈ Ico P.zmin P.zmax, ∫ z in v..P.zmax, P.p0 z v = 1

/-- **Assumptions of the general boost model.** The demographic, epidemiological, birth and
waning assumptions recorded by `Parameters.Assumptions`, together with the general boost law
`IsBoostingLaw`.

Source: [Barbarossa and Röst, *Immuno-epidemiology of a population structured by immune status*
(arXiv:1411.3195v1, §§2.1–2.2, Assumptions 1–3 and model (M1))][barbarossa2014immuno]. -/
structure Assumptions (P : GeneralBoostParameters) (Nstar : ℝ) : Prop where
  zmin_lt_zmax : P.zmin < P.zmax
  β_nonneg : 0 ≤ P.β
  γ_pos : 0 < P.γ
  d_pos : 0 < P.d
  dI_nonneg : 0 ≤ P.dI
  birthRate : BirthRate P.b P.d Nstar
  waningSpeed : WaningSpeed P.g P.zmin P.zmax
  boostingLaw : P.IsBoostingLaw

/-- **Boost gain under the general boost law.** The density gained at status `z` from
interior boosts:
`∫_{zmin}^{z} c₀(v) p₀(z, v) r(v) dv`.

Source: [Barbarossa and Röst, *Immuno-epidemiology of a population structured by immune status*
(arXiv:1411.3195v1, §2.2, (3))][barbarossa2014immuno]. -/
noncomputable def boostGain (P : GeneralBoostParameters) (r : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ v in P.zmin..z, P.c0 v * P.p0 z v * r v

/-- **Maximal boost mass under the general boost law.** The immune mass weighted by the
probability of a boost to maximal immunity:
`∫_{zmin}^{zmax} c_max(v) r(v) dv`.

Source: [Barbarossa and Röst, *Immuno-epidemiology of a population structured by immune status*
(arXiv:1411.3195v1, §2.2, (4))][barbarossa2014immuno]. -/
noncomputable def boostToMax (P : GeneralBoostParameters) (r : ℝ → ℝ) : ℝ :=
  ∫ v in P.zmin..P.zmax, P.cmax v * r v

/-- **Boundary inflow under the general boost law.** The inflow at maximal immunity is
`γ I + β (I / N) ∫_{zmin}^{zmax} c_max(v) r(v) dv`, where
`N = totalPopulation P.toParameters S I r`.

Source: [Barbarossa and Röst, *Immuno-epidemiology of a population structured by immune status*
(arXiv:1411.3195v1, §2.2, (4))][barbarossa2014immuno]. -/
noncomputable def boundaryInflow (P : GeneralBoostParameters) (S I : ℝ) (r : ℝ → ℝ) : ℝ :=
  P.γ * I + P.β * (I / totalPopulation P.toParameters S I r) * P.boostToMax r

/-- **Immune rate under the general boost law.** For a test function `f` and outflow `Λ`, the
weak immune-status rate is
`B f(zmax) - Λ f(zmin) - ∫_{zmin}^{zmax} g(z) f'(z) r(z) dz`
`  - d ∫_{zmin}^{zmax} f(z) r(z) dz`
`  + β (I / N) ∫_{zmin}^{zmax} f(z)`
`      (∫_{zmin}^{z} c₀(v) p₀(z, v) r(v) dv + c₁(z) r(z) - r(z)) dz`,
where `B = boundaryInflow P S I r` and `N = totalPopulation P.toParameters S I r`. The weak
formulation is derived here from model (M1). A.e. joint measurability of the uncurried `p0` is an
explicit formalization condition for these iterated integrals.

Source: [Barbarossa and Röst, *Immuno-epidemiology of a population structured by immune status*
(arXiv:1411.3195v1, §§2.2–2.3, (3)–(6))][barbarossa2014immuno]. -/
noncomputable def immuneRate (P : GeneralBoostParameters) (S I : ℝ) (r : ℝ → ℝ)
    (Λ : ℝ) (f : ℝ → ℝ) : ℝ :=
  P.boundaryInflow S I r * f P.zmax - Λ * f P.zmin -
      (∫ z in P.zmin..P.zmax, P.g z * deriv f z * r z) -
      P.d * (∫ z in P.zmin..P.zmax, f z * r z) +
    P.β * (I / totalPopulation P.toParameters S I r) *
      ∫ z in P.zmin..P.zmax, f z * (P.boostGain r z + P.c1 z * r z - r z)

/-- **Weak solution with outflow under the general boost law.** A weak solution on `[0, ∞)`
with an outflow `Λ` of immune hosts at `zmin` has:
* integrable immune profiles `r(t, ·)` that are continuous in `L¹`, and continuous `S` and `I`;
* positive total population `N(t) = S(t) + I(t) + ∫ r(t, ·)`;
* an interval-integrable outflow `Λ`, with
  `S(t) = S(0) + ∫₀ᵗ susceptibleRate P.toParameters (S s) (I s) (r s) (Λ s) ds` and
  `I(t) = I(0) + ∫₀ᵗ infectiveRate P.toParameters (S s) (I s) (r s) ds`, where both
  integrands are interval-integrable;
* for every `C¹` test function `f`, the interval-integrable immune rate and weak identity
  `∫_{zmin}^{zmax} f(z) r(t, z) dz = ∫_{zmin}^{zmax} f(z) r(0, z) dz`
  `  + ∫₀ᵗ immuneRate P (S s) (I s) (r s) (Λ s) f ds`.
Values at `t < 0`, and of `r(t, z)` for `z ∉ [zmin, zmax]`, are not read.

Source: Derived here from [Barbarossa and Röst, *Immuno-epidemiology of a population structured by
immune status* (arXiv:1411.3195v1, §§2.2–3, (3)–(4) and the proof of
Theorem 3.1)][barbarossa2014immuno]. -/
structure IsWeakSolutionWithOutflow (P : GeneralBoostParameters) (S I : ℝ → ℝ)
    (r : ℝ → ℝ → ℝ) (Λ : ℝ → ℝ) : Prop where
  integrableOn : ∀ t, 0 ≤ t → IntegrableOn (r t) (Icc P.zmin P.zmax)
  tendsto_l1 : ∀ t, 0 ≤ t →
    Tendsto (fun s => ∫ z in P.zmin..P.zmax, |r s z - r t z|) (𝓝[Ici 0] t) (𝓝 0)
  continuousOn_S : ContinuousOn S (Ici 0)
  continuousOn_I : ContinuousOn I (Ici 0)
  totalPopulation_pos : ∀ t, 0 ≤ t → 0 < totalPopulation P.toParameters (S t) (I t) (r t)
  intervalIntegrable_outflow : ∀ t, 0 ≤ t → IntervalIntegrable Λ volume 0 t
  susceptible : ∀ t, 0 ≤ t →
    IntervalIntegrable
      (fun s => susceptibleRate P.toParameters (S s) (I s) (r s) (Λ s)) volume 0 t ∧
      S t = S 0 + ∫ s in (0 : ℝ)..t, susceptibleRate P.toParameters (S s) (I s) (r s) (Λ s)
  infective : ∀ t, 0 ≤ t →
    IntervalIntegrable (fun s => infectiveRate P.toParameters (S s) (I s) (r s)) volume 0 t ∧
      I t = I 0 + ∫ s in (0 : ℝ)..t, infectiveRate P.toParameters (S s) (I s) (r s)
  immune : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → ∀ t, 0 ≤ t →
    IntervalIntegrable (fun s => P.immuneRate (S s) (I s) (r s) (Λ s) f) volume 0 t ∧
      ∫ z in P.zmin..P.zmax, f z * r t z =
        (∫ z in P.zmin..P.zmax, f z * r 0 z) +
          ∫ s in (0 : ℝ)..t, P.immuneRate (S s) (I s) (r s) (Λ s) f

/-- **Weak solution under the general boost law.** A weak solution on `[0, ∞)` with some
integrable outflow at `zmin`.

Source: Made precise here from [Barbarossa and Röst, *Immuno-epidemiology of a population
structured by immune status* (arXiv:1411.3195v1, §3,
Theorems 3.1–3.2)][barbarossa2014immuno]. -/
def IsWeakSolution (P : GeneralBoostParameters) (S I : ℝ → ℝ) (r : ℝ → ℝ → ℝ) : Prop :=
  ∃ Λ : ℝ → ℝ, P.IsWeakSolutionWithOutflow S I r Λ

/-- **Equilibrium under the general boost law.** A triple `(S, I, r)` whose constant-in-time
paths form a weak solution.

Source: Made precise here from [Barbarossa and Röst, *Immuno-epidemiology of a population
structured by immune status* (arXiv:1411.3195v1, §4, disease-free equilibrium before
Theorem 4.1)][barbarossa2014immuno]. -/
def IsEquilibrium (P : GeneralBoostParameters) (S I : ℝ) (r : ℝ → ℝ) : Prop :=
  P.IsWeakSolution (fun _ => S) (fun _ => I) (fun _ => r)

/-- **Disease-free stability under the general boost law.** Stability of the disease-free state
`(Nstar, 0, 0)` for weak solutions whose initial state lies in the nonnegative cone: for every
`ε > 0` there is `δ > 0` such that every such solution starting within `δ` of `(Nstar, 0, 0)` in
`distDiseaseFree P.toParameters` stays within `ε` at every time `t ≥ 0`.

Source: Made precise here from [Barbarossa and Röst, *Immuno-epidemiology of a population
structured by immune status* (arXiv:1411.3195v1, §4, Theorem 4.1 and
Proposition 2)][barbarossa2014immuno]. -/
def IsStableDiseaseFree (P : GeneralBoostParameters) (Nstar : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (S I : ℝ → ℝ) (r : ℝ → ℝ → ℝ), P.IsWeakSolution S I r →
    IsNonneg P.toParameters (S 0) (I 0) (r 0) →
      distDiseaseFree P.toParameters Nstar (S 0) (I 0) (r 0) < δ →
        ∀ t, 0 ≤ t → distDiseaseFree P.toParameters Nstar (S t) (I t) (r t) < ε

/-- **Global disease-free stability under the general boost law.** The disease-free state
`(Nstar, 0, 0)` is stable, and every weak solution whose initial state lies in the nonnegative cone
converges to it:
`distDiseaseFree P.toParameters Nstar (S t) (I t) (r t) → 0` as `t → ∞`.

Source: Made precise here from [Barbarossa and Röst, *Immuno-epidemiology of a population
structured by immune status* (arXiv:1411.3195v1, §4,
Theorem 4.2)][barbarossa2014immuno]. -/
def IsGloballyAsymptoticallyStableDiseaseFree (P : GeneralBoostParameters) (Nstar : ℝ) : Prop :=
  P.IsStableDiseaseFree Nstar ∧
    ∀ (S I : ℝ → ℝ) (r : ℝ → ℝ → ℝ), P.IsWeakSolution S I r →
      IsNonneg P.toParameters (S 0) (I 0) (r 0) →
        Tendsto (fun t => distDiseaseFree P.toParameters Nstar (S t) (I t) (r t)) atTop (𝓝 0)

end GeneralBoostParameters

end Domains.Biology.Epidemiology.ImmuneStatusSIRS
