/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.McKendrickVonFoerster
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The nonlocal age-structured SIR model with vaccination campaigns

Colombo and Garavello (2019) study densities `S(t, a)`, `I(t, a)`, `R(t, a)` of susceptible,
infected and removed (recovered or immune) individuals of age `a ≥ 0` at time `t ∈ [0, T]`,
which solve the McKendrick-type system with nonlocal age-dependent transmission (their (1.1))

* `∂ₜ S + ∂ₐ S = -d_S S - Φ S`,
* `∂ₜ I + ∂ₐ I = -d_I I + Φ S - r_I I`,
* `∂ₜ R + ∂ₐ R = -d_R R + r_I I`,

where `Φ(t, a) = ∫_0^∞ λ(a, a') I(t, a') da'` is the force of infection on susceptibles of age
`a`, with initial age profiles `S₀, I₀, R₀` and inflows `S_b, I_b, R_b` at age `0` (their (2.1)).
Vaccination enters through jump conditions:

* **age-targeted policy** (their (1.2)): at ages `0 < ā₁ < ⋯ < ā_N` a fraction `η_j(t) ∈ [0, 1]`
  of the susceptibles is vaccinated: `S(t, ā_j+) = (1 - η_j(t)) S(t, ā_j-)`,
  `I(t, ā_j+) = I(t, ā_j-)` and `R(t, ā_j+) = R(t, ā_j-) + η_j(t) S(t, ā_j-)`;
* **time-targeted policy** (their (1.5)): at times `0 < t̄₁ < ⋯ < t̄_N` a fraction
  `ν_k(a) ∈ [0, 1]` of the susceptibles of each age is vaccinated:
  `S(t̄_k+, a) = (1 - ν_k(a)) S(t̄_k-, a)`, `I(t̄_k+, a) = I(t̄_k-, a)` and
  `R(t̄_k+, a) = R(t̄_k-, a) + ν_k(a) S(t̄_k-, a)`.

## Solutions

Solutions are taken along characteristics
(`Domains.Biology.Epidemiology.McKendrickVonFoerster.IsSolution`), compartment by compartment,
with the balance terms evaluated at the solution itself, and with sections that depend
continuously on time in `L¹(ℝ⁺)`, as in the source's Definition 4.3. The jump conditions are
imposed as the source's proofs of its Theorems 2.1 and 2.2 impose them:

* for the age-targeted policy, set `ā₀ = 0`. On each strip `[ā_k, ā_{k+1})` (the last one
  `[ā_N, ∞)`), the solution is the shifted density `(t, x) ↦ (S, I, R)(t, ā_k + x)` of a solution
  on `[0, T] × [0, ∞)`, its strip function (the source's `u_{1+3k}, u_{2+3k}, u_{3+3k}` of
  (4.47)). The strip function of strip `0` has inflow `(S_b, I_b, R_b)`; that of strip `j + 1` has
  as inflow the jump applied to the value of the strip function of strip `j` at the vaccination
  age, which is the limit of `(S, I, R)` along the characteristic that reaches age `ā_{j+1}` from
  below (the source's (4.50)). The force of infection is that of the whole density `I`;
* for the time-targeted policy, set `t̄₀ = 0`. On each slab `[t̄_k, t̄_{k+1})` (the last one
  `[t̄_N, T]`), the solution is the time-shifted density of a solution on
  `[0, t̄_{k+1} - t̄_k] × [0, ∞)` (on `[0, T - t̄_N] × [0, ∞)` for the last), its slab function,
  continuous in time in `L¹(ℝ⁺)` on that closed interval. The slab function of slab `0` starts
  from `(S₀, I₀, R₀)`, and that of slab `j + 1` from the jump applied to the final profile of the
  slab function of slab `j` (the source's (4.51)). So the solution is right-continuous in time,
  and its value at `t̄_k` is the profile after the campaign.

For the age-targeted policy, `(S, I, R)` itself is continuous in time in `L¹(ℝ⁺)` on `[0, T]`.
For the linear problem of each compartment, with the other densities fixed, the source's §4.2
identifies its distributional solution with the solution along characteristics (formula
(4.9)), which is how both notions agree.

Norms in `L¹([0, ∞))` are `eLpNorm · 1 (volume.restrict (Ici 0))`, and `MemLp · 1` is
membership in `L¹`.

## Hypotheses

* `TransmissionBounds Λinf ΛL κ` is the source's hypothesis (λ), (2.2)–(2.3), on the kernel `κ`;
* `RateBounds T Rinf RL R1 φ` is the source's hypothesis (dr), (2.4)–(2.6), for one of the rates
  `d_S, d_I, d_R, r_I`, with `IsCaratheodory` its Definition 4.2;
* `IsInitialProfile` and `IsInflow` are its hypothesis (IB), (2.7), for one compartment;
* `IsAgeControl` and `IsTimeControl` are its controls, of bounded variation with values in
  `[0, 1]`. The source writes `ν ∈ BV(𝕀; [0, 1]^N)` for the time-targeted control as for the
  age-targeted one, but `ν_k` is a function of age (its (1.5)), so here it has bounded variation
  in age.

## References

* R. M. Colombo and M. Garavello, *Well posedness and control in a nonlocal SIR model*, Appl.
  Math. Optim. 84 (2021), 737–771, doi:10.1007/s00245-020-09660-9; preprint arXiv:1910.07389,
  Sections 1, 2 and 4 (equation and theorem numbers refer to the preprint).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Domains.Biology.Epidemiology.AgeStructuredSIRVaccination

open Domains.Biology.Epidemiology.McKendrickVonFoerster (IsSolution)

/-! ### Rates and hypotheses -/

/-- **Rates of the age-structured SIR model**, as functions of time `t` and age `a` (read for
`t ∈ [0, T]` and `a ≥ 0`), and the transmission kernel `λ(a, a')` (read for `a, a' ≥ 0`), the
rate at which susceptibles of age `a` are infected by infected individuals of age `a'`. -/
structure Rates where
  /-- The transmission kernel `λ(a, a')`. -/
  transmission : ℝ → ℝ → ℝ
  /-- The death rate `d_S(t, a)` of susceptibles. -/
  deathS : ℝ → ℝ → ℝ
  /-- The death rate `d_I(t, a)` of infected individuals. -/
  deathI : ℝ → ℝ → ℝ
  /-- The death rate `d_R(t, a)` of removed individuals. -/
  deathR : ℝ → ℝ → ℝ
  /-- The recovery rate `r_I(t, a)` of infected individuals. -/
  recovery : ℝ → ℝ → ℝ

/-- **Rates shifted in age** by `c`, for `d_S, d_I, d_R, r_I`: `(t, x) ↦ φ(t, c + x)`. The
transmission kernel is kept. -/
def Rates.shiftAge (m : Rates) (c : ℝ) : Rates where
  transmission := m.transmission
  deathS t x := m.deathS t (c + x)
  deathI t x := m.deathI t (c + x)
  deathR t x := m.deathR t (c + x)
  recovery t x := m.recovery t (c + x)

/-- **Rates shifted in time** by `d`, for `d_S, d_I, d_R, r_I`: `(t, a) ↦ φ(d + t, a)`. The
transmission kernel is kept. -/
def Rates.shiftTime (m : Rates) (d : ℝ) : Rates where
  transmission := m.transmission
  deathS t a := m.deathS (d + t) a
  deathI t a := m.deathI (d + t) a
  deathR t a := m.deathR (d + t) a
  recovery t a := m.recovery (d + t) a

/-- **Hypothesis (λ) on the transmission kernel** (Colombo and Garavello 2019, (2.2)–(2.3)), with
constants `Λinf, ΛL > 0`: the kernel `λ` is
continuous on `[0, ∞) × [0, ∞)`; `‖λ‖_{L^∞} + TV(λ(·, a'); [0, ∞)) ≤ Λinf` for every `a' ≥ 0`,
written with a bound `M` of `|λ|` on the quadrant (for a continuous kernel the essential supremum
on the quadrant is the supremum); and `|λ(a₁, a') - λ(a₂, a')| ≤ ΛL |a₁ - a₂|` for all
`a₁, a₂, a' ≥ 0`. -/
def TransmissionBounds (Λinf ΛL : ℝ) (κ : ℝ → ℝ → ℝ) : Prop :=
  0 < Λinf ∧ 0 < ΛL ∧ ContinuousOn (Function.uncurry κ) (Ici 0 ×ˢ Ici 0) ∧
    (∃ M : ℝ, (∀ a a', 0 ≤ a → 0 ≤ a' → |κ a a'| ≤ M) ∧
      ∀ a', 0 ≤ a' → ENNReal.ofReal M + eVariationOn (fun a => κ a a') (Ici 0) ≤
        ENNReal.ofReal Λinf) ∧
    ∀ a₁ a₂ a', 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a' → |κ a₁ a' - κ a₂ a'| ≤ ΛL * |a₁ - a₂|

/-- **Carathéodory function** on `[0, T] × [0, ∞)` (Colombo and Garavello 2019, Definition 4.2,
items 1 and 2): `t ↦ φ(t, a)` is almost everywhere measurable on `[0, T]` (Lebesgue measurable
there) for every `a ≥ 0`, and `a ↦ φ(t, a)` is continuous on `[0, ∞)` for almost every
`t ∈ [0, T]`. -/
def IsCaratheodory (T : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ a, 0 ≤ a → AEStronglyMeasurable (fun t => φ t a) (volume.restrict (Icc 0 T))) ∧
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)), ContinuousOn (φ t) (Ici 0)

-- Item 3 of Definition 4.2 of Colombo and Garavello (2019) (local bounds and local Lipschitz
-- bounds in age) follows
-- from the global bounds (2.4)–(2.5) of `RateBounds`.

/-- **Hypothesis (dr) on a rate** (Colombo and Garavello 2019, (2.4)–(2.6)), for one rate `φ` (one
of `d_S, d_I, d_R, r_I`), with constants `Rinf, RL, R1 > 0`:

* `φ` is a Carathéodory function on `[0, T] × [0, ∞)`;
* `‖φ‖_{L^∞([0, T] × [0, ∞))} + TV(φ(t, ·); [0, ∞)) ≤ Rinf` for every `t ∈ [0, T]`, written with
  an almost-everywhere bound `M` of `|φ|`;
* `|φ(t, a₂) - φ(t, a₁)| ≤ RL |a₂ - a₁|` for every `t ∈ [0, T]` and all `a₁, a₂ ≥ 0`;
* `φ ∈ C⁰([0, T]; L¹([0, ∞)))` with `‖φ(t, ·)‖_{L¹} ≤ R1` for every `t ∈ [0, T]`: each section
  `φ(t, ·)` is in `L¹([0, ∞))`, with `L¹` norm at most `R1`, and `‖φ(t', ·) - φ(t, ·)‖_{L¹} → 0`
  as `t' → t` in `[0, T]`. -/
def RateBounds (T Rinf RL R1 : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  0 < Rinf ∧ 0 < RL ∧ 0 < R1 ∧ IsCaratheodory T φ ∧
    (∃ M : ℝ, (∀ᵐ p ∂(volume.restrict (Icc 0 T ×ˢ Ici 0)), |φ p.1 p.2| ≤ M) ∧
      ∀ t ∈ Icc 0 T, ENNReal.ofReal M + eVariationOn (φ t) (Ici 0) ≤ ENNReal.ofReal Rinf) ∧
    (∀ t ∈ Icc 0 T, ∀ a₁ a₂, 0 ≤ a₁ → 0 ≤ a₂ → |φ t a₂ - φ t a₁| ≤ RL * |a₂ - a₁|) ∧
    (∀ t ∈ Icc 0 T, MemLp (φ t) 1 (volume.restrict (Ici 0)) ∧
      eLpNorm (φ t) 1 (volume.restrict (Ici 0)) ≤ ENNReal.ofReal R1) ∧
    ∀ t ∈ Icc 0 T,
      Tendsto (fun t' => eLpNorm (φ t' - φ t) 1 (volume.restrict (Ici 0))) (𝓝[Icc 0 T] t) (𝓝 0)

/-- **Initial age profile** as in hypothesis (IB) of Colombo and Garavello (2019), (2.7): a
nonnegative function on
`[0, ∞)`, integrable there and of bounded variation there. -/
def IsInitialProfile (u₀ : ℝ → ℝ) : Prop :=
  (∀ a, 0 ≤ a → 0 ≤ u₀ a) ∧ IntegrableOn u₀ (Ici 0) ∧ BoundedVariationOn u₀ (Ici 0)

/-- **Inflow at age `0`** as in hypothesis (IB) of Colombo and Garavello (2019), (2.7): a
nonnegative function on
`[0, T]`, integrable there and of bounded variation there. -/
def IsInflow (T : ℝ) (b : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, 0 ≤ b t) ∧ IntegrableOn b (Icc 0 T) ∧ BoundedVariationOn b (Icc 0 T)

/-- **Vaccination ages** `0 < ā₀ < ā₁ < ⋯` of the age-targeted policy (the ages
`ā₁ < ⋯ < ā_N` of Colombo and Garavello 2019, (1.2), indexed from `0` here). -/
def IsVaccinationAges {N : ℕ} (ages : Fin N → ℝ) : Prop :=
  StrictMono ages ∧ ∀ j, 0 < ages j

/-- **Age-targeted control** `η = (η_j)_j ∈ BV([0, T]; [0, 1]^N)`: each `η_j` takes values in
`[0, 1]` on `[0, T]` and has bounded variation on `[0, T]`. -/
def IsAgeControl (T : ℝ) {N : ℕ} (η : Fin N → ℝ → ℝ) : Prop :=
  ∀ j, (∀ t ∈ Icc 0 T, η j t ∈ Icc (0 : ℝ) 1) ∧ BoundedVariationOn (η j) (Icc 0 T)

/-- **Campaign times** `0 < t̄₀ < t̄₁ < ⋯ ≤ T` of the time-targeted policy (the times
`t̄₁ < ⋯ < t̄_N` of Colombo and Garavello 2019, (1.5), indexed from `0` here), in `(0, T]`. -/
def IsCampaignTimes (T : ℝ) {N : ℕ} (times : Fin N → ℝ) : Prop :=
  StrictMono times ∧ ∀ k, times k ∈ Ioc 0 T

/-- **Time-targeted control** `ν = (ν_k)_k`: each `ν_k` takes values in `[0, 1]` on `[0, ∞)` and
has bounded variation on `[0, ∞)`. -/
def IsTimeControl {N : ℕ} (ν : Fin N → ℝ → ℝ) : Prop :=
  ∀ k, (∀ a, 0 ≤ a → ν k a ∈ Icc (0 : ℝ) 1) ∧ BoundedVariationOn (ν k) (Ici 0)

/-! ### The balance terms -/

/-- **Force of infection** `Φ(t, a) = ∫_0^∞ λ(a, a') I(t, a') da'` on susceptibles of age
`a` at time `t`. -/
noncomputable def forceOfInfection (κ : ℝ → ℝ → ℝ) (I : ℝ → ℝ → ℝ) (t a : ℝ) : ℝ :=
  ∫ a' in Ici 0, κ a a' * I t a'

/-- **Balance term of the susceptibles**, `-d_S S - Φ S`, for a force of infection `Φ`. -/
def sourceS (m : Rates) (Φ S : ℝ → ℝ → ℝ) (t a : ℝ) : ℝ :=
  -(m.deathS t a * S t a) - Φ t a * S t a

/-- **Balance term of the infected**, `-d_I I + Φ S - r_I I`, for a force of infection `Φ`. -/
def sourceI (m : Rates) (Φ S I : ℝ → ℝ → ℝ) (t a : ℝ) : ℝ :=
  -(m.deathI t a * I t a) + Φ t a * S t a - m.recovery t a * I t a

/-- **Balance term of the removed**, `-d_R R + r_I I`. -/
def sourceR (m : Rates) (I R : ℝ → ℝ → ℝ) (t a : ℝ) : ℝ :=
  -(m.deathR t a * R t a) + m.recovery t a * I t a

/-! ### The age-targeted policy -/

/-- **Start of strip `k`** of the age-targeted policy: `0` for `k = 0`, and the vaccination
age `ages j` for `k = j + 1`. -/
def stripStart {N : ℕ} (ages : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.cons 0 ages

/-- **Solution of the age-structured SIR model with age-targeted vaccination.** `(S, I, R)`
solves the nonlocal age-structured SIR model on `[0, T] × [0, ∞)` with rates `m`, inflows
`S_b, I_b, R_b` at age `0`, initial profiles `S₀, I₀, R₀`, and the age-targeted vaccination policy
at the ages `ages` with control `η` (Colombo and Garavello 2019, (1.1), (1.2) and (2.1)):

* `S, I, R ∈ C⁰([0, T]; L¹([0, ∞)))`: for `t ∈ [0, T]` the sections `S(t, ·), I(t, ·), R(t, ·)`
  are in `L¹([0, ∞))`, and `‖S(t') - S(t)‖_{L¹} + ‖I(t') - I(t)‖_{L¹} + ‖R(t') - R(t)‖_{L¹} → 0`
  as `t' → t` in `[0, T]`;
* there are strip functions `Ss k, Is k, Rs k` (`k = 0, …, N`) such that, with `c_k` the left end
  of strip `k` (`stripStart ages k`), `Φ(t, a) = ∫_0^∞ λ(a, a') I(t, a') da'` the force of infection
  of the whole density `I`, and the rates and `Φ` shifted in age by `c_k`, the triple
  `(Ss k, Is k, Rs k)` solves along characteristics on `[0, T] × [0, ∞)` the equations
  `∂ₜ Ss k + ∂ₓ Ss k = -d_S Ss k - Φ Ss k`, `∂ₜ Is k + ∂ₓ Is k = -d_I Is k + Φ Ss k - r_I Is k`,
  `∂ₜ Rs k + ∂ₓ Rs k = -d_R Rs k + r_I Is k`, with initial profiles `x ↦ (S₀, I₀, R₀)(c_k + x)`;
* the inflow of strip `0` is `(S_b, I_b, R_b)`, and that of strip `j + 1` at time `t` is
  `((1 - η_j(t)) Sⱼ, Iⱼ, Rⱼ + η_j(t) Sⱼ)`, where `(Sⱼ, Iⱼ, Rⱼ)` is the value of the strip functions
  of strip `j` at time `t` and relative age `ages j - c_j`, the vaccination age `ages j`;
* `(S, I, R)(t, a) = (Ss k, Is k, Rs k)(t, a - c_k)` for `t ∈ [0, T]` and `a` in strip `k`:
  `a ≥ c_k` and `a < ages j` for every `j ≥ k`. -/
def IsAgeTargetedSolution (T : ℝ) (m : Rates) (Sb Ib Rb : ℝ → ℝ) {N : ℕ} (ages : Fin N → ℝ)
    (η : Fin N → ℝ → ℝ) (S₀ I₀ R₀ : ℝ → ℝ) (S I R : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemLp (S t) 1 (volume.restrict (Ici 0)) ∧
    MemLp (I t) 1 (volume.restrict (Ici 0)) ∧ MemLp (R t) 1 (volume.restrict (Ici 0))) ∧
  (∀ t ∈ Icc 0 T, Tendsto (fun t' => eLpNorm (S t' - S t) 1 (volume.restrict (Ici 0)) +
      eLpNorm (I t' - I t) 1 (volume.restrict (Ici 0)) +
      eLpNorm (R t' - R t) 1 (volume.restrict (Ici 0))) (𝓝[Icc 0 T] t) (𝓝 0)) ∧
  ∃ Ss Is Rs : Fin (N + 1) → ℝ → ℝ → ℝ,
    (∀ k : Fin (N + 1),
      IsSolution T
        (sourceS (m.shiftAge (stripStart ages k))
          (fun t x => forceOfInfection m.transmission I t (stripStart ages k + x)) (Ss k))
        (fun x => S₀ (stripStart ages k + x))
        (Fin.cases (motive := fun _ => ℝ → ℝ) Sb
          (fun j t => (1 - η j t) * Ss j.castSucc t (ages j - stripStart ages j.castSucc)) k)
        (Ss k) ∧
      IsSolution T
        (sourceI (m.shiftAge (stripStart ages k))
          (fun t x => forceOfInfection m.transmission I t (stripStart ages k + x)) (Ss k) (Is k))
        (fun x => I₀ (stripStart ages k + x))
        (Fin.cases (motive := fun _ => ℝ → ℝ) Ib
          (fun j t => Is j.castSucc t (ages j - stripStart ages j.castSucc)) k)
        (Is k) ∧
      IsSolution T
        (sourceR (m.shiftAge (stripStart ages k)) (Is k) (Rs k))
        (fun x => R₀ (stripStart ages k + x))
        (Fin.cases (motive := fun _ => ℝ → ℝ) Rb
          (fun j t => Rs j.castSucc t (ages j - stripStart ages j.castSucc) +
            η j t * Ss j.castSucc t (ages j - stripStart ages j.castSucc)) k)
        (Rs k)) ∧
    ∀ k : Fin (N + 1), ∀ t a, 0 ≤ t → t ≤ T → stripStart ages k ≤ a →
      (∀ j : Fin N, k.val ≤ j.val → a < ages j) →
      S t a = Ss k t (a - stripStart ages k) ∧ I t a = Is k t (a - stripStart ages k) ∧
        R t a = Rs k t (a - stripStart ages k)

/-! ### The time-targeted policy -/

/-- **Start of slab `k`** of the time-targeted policy: `0` for `k = 0`, and the campaign time
`times j` for `k = j + 1`. -/
def slabStart {N : ℕ} (times : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.cons 0 times

/-- **End of slab `k`** of the time-targeted policy: the campaign time `times k` for `k < N`, and
the horizon `T` for `k = N`. -/
def slabEnd (T : ℝ) {N : ℕ} (times : Fin N → ℝ) : Fin (N + 1) → ℝ :=
  Fin.snoc times T

/-- **Solution of the age-structured SIR model with time-targeted vaccination.** `(S, I, R)`
solves the nonlocal age-structured SIR model on `[0, T] × [0, ∞)` with rates `m`, inflows
`S_b, I_b, R_b` at age `0`, initial profiles `S₀, I₀, R₀`, and the time-targeted vaccination
policy at the campaign times `times` with control `ν` (Colombo and Garavello 2019, (1.1), (1.5)
and (2.1)):
there are slab functions `Ss k, Is k, Rs k` (`k = 0, …, N`) such that, with `d_k` and `e_k` the
start and the end of slab `k` (`slabStart times k`, `slabEnd T times k`) and `D_k = e_k - d_k`,

* `Ss k, Is k, Rs k ∈ C⁰([0, D_k]; L¹([0, ∞)))`: for `t ∈ [0, D_k]` their sections are in
  `L¹([0, ∞))`, and the sum of the `L¹` distances of the three sections at `t'` and at `t` tends
  to `0` as `t' → t` in `[0, D_k]`;
* with the rates shifted in time by `d_k` and `Φ_k(t, a) = ∫_0^∞ λ(a, a') Is k (t, a') da'`, the
  triple `(Ss k, Is k, Rs k)` solves along characteristics on `[0, D_k] × [0, ∞)` the equations
  `∂ₜ Ss k + ∂ₐ Ss k = -d_S Ss k - Φ_k Ss k`, `∂ₜ Is k + ∂ₐ Is k = -d_I Is k + Φ_k Ss k - r_I Is k`,
  `∂ₜ Rs k + ∂ₐ Rs k = -d_R Rs k + r_I Is k`, with inflows `t ↦ (S_b, I_b, R_b)(d_k + t)` at
  age `0`;
* the initial profiles of slab `0` are `(S₀, I₀, R₀)`, and those of slab `j + 1` at age `a` are
  `((1 - ν_j(a)) Sⱼ, Iⱼ, Rⱼ + ν_j(a) Sⱼ)`, where `(Sⱼ, Iⱼ, Rⱼ)` is the value of the slab functions
  of slab `j` at its final time `D_j` and age `a`;
* `(S, I, R)(t, a) = (Ss k, Is k, Rs k)(t - d_k, a)` for `a ≥ 0` and `t` in slab `k`: `d_k ≤ t ≤ T`
  and `t < times j` for every `j ≥ k`. -/
def IsTimeTargetedSolution (T : ℝ) (m : Rates) (Sb Ib Rb : ℝ → ℝ) {N : ℕ} (times : Fin N → ℝ)
    (ν : Fin N → ℝ → ℝ) (S₀ I₀ R₀ : ℝ → ℝ) (S I R : ℝ → ℝ → ℝ) : Prop :=
  ∃ Ss Is Rs : Fin (N + 1) → ℝ → ℝ → ℝ,
    (∀ k : Fin (N + 1), ∀ t ∈ Icc 0 (slabEnd T times k - slabStart times k),
      MemLp (Ss k t) 1 (volume.restrict (Ici 0)) ∧ MemLp (Is k t) 1 (volume.restrict (Ici 0)) ∧
        MemLp (Rs k t) 1 (volume.restrict (Ici 0))) ∧
    (∀ k : Fin (N + 1), ∀ t ∈ Icc 0 (slabEnd T times k - slabStart times k),
      Tendsto (fun t' => eLpNorm (Ss k t' - Ss k t) 1 (volume.restrict (Ici 0)) +
          eLpNorm (Is k t' - Is k t) 1 (volume.restrict (Ici 0)) +
          eLpNorm (Rs k t' - Rs k t) 1 (volume.restrict (Ici 0)))
        (𝓝[Icc 0 (slabEnd T times k - slabStart times k)] t) (𝓝 0)) ∧
    (∀ k : Fin (N + 1),
      IsSolution (slabEnd T times k - slabStart times k)
        (sourceS (m.shiftTime (slabStart times k)) (forceOfInfection m.transmission (Is k)) (Ss k))
        (Fin.cases (motive := fun _ => ℝ → ℝ) S₀
          (fun j a => (1 - ν j a) * Ss j.castSucc (times j - slabStart times j.castSucc) a) k)
        (fun t => Sb (slabStart times k + t)) (Ss k) ∧
      IsSolution (slabEnd T times k - slabStart times k)
        (sourceI (m.shiftTime (slabStart times k)) (forceOfInfection m.transmission (Is k)) (Ss k)
          (Is k))
        (Fin.cases (motive := fun _ => ℝ → ℝ) I₀
          (fun j a => Is j.castSucc (times j - slabStart times j.castSucc) a) k)
        (fun t => Ib (slabStart times k + t)) (Is k) ∧
      IsSolution (slabEnd T times k - slabStart times k)
        (sourceR (m.shiftTime (slabStart times k)) (Is k) (Rs k))
        (Fin.cases (motive := fun _ => ℝ → ℝ) R₀
          (fun j a => Rs j.castSucc (times j - slabStart times j.castSucc) a +
            ν j a * Ss j.castSucc (times j - slabStart times j.castSucc) a) k)
        (fun t => Rb (slabStart times k + t)) (Rs k)) ∧
    ∀ k : Fin (N + 1), ∀ t a, slabStart times k ≤ t → t ≤ T → 0 ≤ a →
      (∀ j : Fin N, k.val ≤ j.val → t < times j) →
      S t a = Ss k (t - slabStart times k) a ∧ I t a = Is k (t - slabStart times k) a ∧
        R t a = Rs k (t - slabStart times k) a

/-- **Initial profile bounded by `K`**: an initial profile (`IsInitialProfile`) whose `L¹` norm
and total variation on `[0, ∞)` are at most `K`. -/
def IsInitialProfileBoundedBy (K : ℝ) (u₀ : ℝ → ℝ) : Prop :=
  IsInitialProfile u₀ ∧ eLpNorm u₀ 1 (volume.restrict (Ici 0)) ≤ ENNReal.ofReal K ∧
    eVariationOn u₀ (Ici 0) ≤ ENNReal.ofReal K

/-- **Slab `k`** of the time-targeted policy, as a set of times: `d_k ≤ t ≤ T` and `t < times j` for
every `j ≥ k`, where `d_k = slabStart times k`; that is `[d_k, times k)` for `k < N`, and `[d_N, T]`
for `k = N`. -/
def slab (T : ℝ) {N : ℕ} (times : Fin N → ℝ) (k : Fin (N + 1)) : Set ℝ :=
  {t | slabStart times k ≤ t ∧ t ≤ T ∧ ∀ j : Fin N, k.val ≤ j.val → t < times j}

end Domains.Biology.Epidemiology.AgeStructuredSIRVaccination
