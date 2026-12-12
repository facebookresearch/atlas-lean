/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Weekly bang-bang structure of optimal vaccination with linear costs

A population is split into `K` groups (regions or ages) of sizes `n i > 0`. In group `i`,
`s t i` is the susceptible fraction, `x t i : Fin d → ℝ` the fractions in the other disease
stages, and `V t` the total vaccinated population. Vaccination at rate `u t i ≥ 0` moves
susceptibles out of `s`:

  `ṡ⁽ⁱ⁾ = -s⁽ⁱ⁾ fᵢ(x) - uᵢ s⁽ⁱ⁾`,  `ẋ⁽ⁱ⁾ = s⁽ⁱ⁾ fᵢ(x) e₁ + g(x⁽ⁱ⁾)`,  `V̇ = ∑ᵢ uᵢ nᵢ s⁽ⁱ⁾`,

where `fᵢ` is the force of infection, `g` the within-group progression and `e₁` the stage that
new infections enter (`Model.first`). Healthcare capacity gives the mixed control-state
constraint `0 ≤ uᵢ s⁽ⁱ⁾ ≤ vᵢᵐᵃˣ`, and weekly shipments of at most `V_wᵐᵃˣ` doses give the
cumulative supply `D(t) = ∑_{m ≤ w} V_mᵐᵃˣ` on `[7w, 7(w+1))`, smoothed to `Dε` and imposed as
the pure state constraint `V ≤ Dε`. The cost `J[u] = c_v V(T) + ∑ᵢ nᵢ ∫₀ᵀ f₀(x⁽ⁱ⁾)` is linear
in the vaccination total and in the per-capita health cost `f₀`.

The result stated here is that the problem is well posed (`Model.IsSolution` has a unique
nonnegative solution with `s⁽ⁱ⁾` bounded below by a positive constant, and the problem has a
global minimiser whose multiplier is normal), and that, when `fᵢ`, `f₀` and `g` are linear and
vaccination reaches a cost-bearing stage, the optimal control is bang-bang with at most one
switch per week: on each week window `W_{w,ε} = [7w + ε, 7(w+1) - ε]` each group is vaccinated
at full capacity from the start of the week until a switching time and not at all afterwards,
and vaccination stops as soon as the stock is exhausted.

## How this states the source

* The disease stages are indexed by `Fin d` and `Model.first` is the stage `e₁` that new
  infections enter, which is also the stage whose adjoint `ψ₁^{x⁽ⁱ⁾}` the source compares with
  `ψᵢˢ`. A `Model` exists only for `d ≥ 1`, since `Model.first : Fin d`.
* The state and adjoint equations are in integral (Carathéodory) form, which is exactly
  absolute continuity together with the differential equation almost everywhere; the source's
  solutions and adjoints are absolutely continuous. Boundedness of a solution on `[0, T]`,
  which Proposition 1 also asserts, follows from its continuity there.
* Controls are measurable functions bounded on `[0, T]` with nonnegative values. Changing a
  control on a null set changes neither the trajectory nor the cost, so this is the source's
  class `L^∞([0, T]; ℝ^K_{≥0})`, and the conclusions about the control hold almost everywhere.
* The source assumes `fᵢ(x) ≥ 0` for `x ≥ 0`, which is what `Model.IsAdmissible` asks. It types
  `f₀ : ℝ^d → ℝ_{≥0}`; since Assumption 1(b) makes `f₀` linear, and a nonzero linear function
  is negative somewhere, `f₀ ≥ 0` is likewise asked on the nonnegative orthant, where the
  trajectories live and where the running cost is evaluated. The source states no smoothness
  for `f₀`, while the adjoint system (11) differentiates it, so `f₀` is asked here to be
  continuously differentiable.
* The source obtains the multipliers from the maximum principle of Arutyunov, Karamzin and
  Pereira under regularity conditions it does not spell out. The statement below therefore
  takes a multiplier of the optimal process as a hypothesis rather than asserting that one
  exists. Nonnegativity of `λ`, which the source lists, follows from `λ` nonincreasing with
  `λ(T) = 0`.
* The source's Assumption 1(d) asks that vaccination reach a cost-bearing stage, through a
  chain of stages `iₖ` with `G_{iₖ₊₁,iₖ} > 0` whose first element the proof of Lemma 1 takes to
  be the stage `e₁`. It is stated here as: some stage `l` with `c l > 0` is reachable from
  `Model.first` in the digraph with an edge from `a` to `b` when `G b a > 0`. The reachability
  is reflexive, since that proof treats `c₁ > 0` as a case of its own.
* `Dε ≥ 0` on `[0, T]` is assumed, so that the zero control is admissible; the source's
  compatibility condition is `V(0) = 0 ≤ Dε(0)`.

## Two hypotheses the source's statements leave out

Both are used by the source's own proofs, and without them the corresponding claims are false.

* **Proposition 2 (a global minimum exists).** Its proof bounds the admissible controls by
  `vᵢᵐᵃˣ / lᵢ` at (4), with the `lᵢ` of Proposition 1. That `lᵢ` is `s⁽ⁱ⁾(0) e^{-Cᵢ T}` with
  `Cᵢ` depending on `‖u‖∞`, so it is not a bound uniform over the admissible processes, and
  without a uniform bound the infimum need not be attained: for `K = d = 1`, `f ≡ 1`, `g ≡ 0`,
  `f₀(y) = y₁`, `c_v = 1`, `vᵐᵃˣ = 1`, `T = 7`, `s₀ = 1/2`, `x₀ = 0` and a supply that never
  binds, the cost decreases strictly as the vaccination flux `u s` is held at `vᵐᵃˣ` for
  longer, and the infimum is reached only in the limit where `s` hits `0`, which no bounded
  control attains. Item 2 below therefore assumes the uniform lower bound on `s⁽ⁱ⁾` that the
  proof uses at (4).
* **Proposition 3 (every multiplier is normal).** Its proof concludes `V(t) < Dε(t)` from
  `V(t) = 0`, which needs `Dε > 0`. With `Dε ≡ 0` and no supply, every admissible process has
  `V ≡ 0` and cost `0`, so the zero process is optimal, and `λ₀ = 0` with `ψ ≡ 0`, a
  nonincreasing `λ ≥ 0` vanishing at `T`, `r = 0` and the `r'` that the stationarity condition
  (13) then forces is a multiplier of it. Item 3 below therefore assumes `Dε > 0` on `[0, T]`.

## Sources

* L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in Metapopulation
  Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025), Section II (model (1),
  conservation (2), constraints (3) and (5), cost (6) and problem (7)), Propositions 1-3,
  Section III (the Hamiltonian (9), the non-triviality condition (10), the adjoint system (11),
  the endpoint conditions (12), the stationarity (13) and complementarity (14) conditions, and
  the properties (i)-(iii) of `λ`), Assumption 1, Remark 2, Lemma 1, Theorem 1 and Theorem 2.
  All locators refer to that version. <https://doi.org/10.48550/arXiv.2503.15154>
* L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in Metapopulation
  Epidemics With Linear Cost Structures*, IEEE Control Systems Letters 9 (2025), 492-497,
  <https://doi.org/10.1109/lcsys.2025.3575227>: the published letter.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.WeeklyBangBangVaccinationWanted

open MeasureTheory Set

variable {K d : ℕ}

/-- **The metapopulation vaccination model.** The data of the source's system (1), its
constraints (3) and (5) and its cost (6): `K` groups, `d` disease stages besides the
susceptibles, and a horizon of `weeks` weeks.

Source: L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in
Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025),
Section II. -/
structure Model (K d : ℕ) where
  /-- The group sizes `nᵢ > 0`. -/
  n : Fin K → ℝ
  /-- The forces of infection `fᵢ(x)`, functions of the stages of every group. -/
  f : Fin K → (Fin K → Fin d → ℝ) → ℝ
  /-- The within-group disease progression `g`. -/
  g : (Fin d → ℝ) → Fin d → ℝ
  /-- The per-capita health cost `f₀`. -/
  f₀ : (Fin d → ℝ) → ℝ
  /-- The stage `e₁` that new infections enter, whose adjoint the source writes `ψ₁^{x⁽ⁱ⁾}`. -/
  first : Fin d
  /-- The unit cost `c_v > 0` of a vaccination. -/
  cv : ℝ
  /-- The maximal vaccination rates `vᵢᵐᵃˣ`. -/
  vmax : Fin K → ℝ
  /-- The number of weeks; the horizon is `T = 7 * weeks`. -/
  weeks : ℕ
  /-- The maximal weekly supplies `V_wᵐᵃˣ`. -/
  supply : ℕ → ℝ
  /-- The smoothed cumulative supply `Dε`. -/
  Dsmooth : ℝ → ℝ
  /-- The smoothing parameter `ε > 0`. -/
  ε : ℝ

/-- **The horizon** `T = 7 * weeks` of the model, a whole number of weeks.

Source: L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in
Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025), Section II
(`T` is a multiple of `7`). -/
def Model.horizon (M : Model K d) : ℝ := 7 * (M.weeks : ℝ)

/-- **The week window** `W_{w,ε} = [7w + ε, 7(w+1) - ε]`, the part of week `w` away from the
shipment days, where the smoothed supply `Dε` is constant.

Source: L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in
Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025),
Theorem 1. -/
def Model.weekWindow (M : Model K d) (w : ℕ) : Set ℝ :=
  Icc (7 * (w : ℝ) + M.ε) (7 * ((w : ℝ) + 1) - M.ε)

/-- **The standing assumptions on the model.** Positive group sizes; twice continuously
differentiable `fᵢ`, `g` and `Dε`, and continuously differentiable `f₀`; `fᵢ` and `f₀`
nonnegative on the nonnegative orthant; `g(0) = 0`, `g` essentially nonnegative and summing to
zero, so that the total population stays constant and the nonnegative orthant is invariant; a
positive vaccination cost; nonnegative capacities and weekly supplies; a smoothing parameter
`ε` with `0 < 2ε < 7`, so that the week windows are nondegenerate; `Dε` equal to the cumulative
supply `D` on each week of the horizon away from the `ε/2`-neighbourhoods of the shipment days;
and `Dε ≥ 0`, so that the zero control is admissible.

Source: L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in
Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025), Section II
(the standing assumptions, the conservation condition (2), and the definition of `Dε`). -/
def Model.IsAdmissible (M : Model K d) : Prop :=
  (∀ i, 0 < M.n i) ∧
    (∀ i, ContDiff ℝ 2 (M.f i)) ∧
    (∀ i y, (∀ j k, 0 ≤ y j k) → 0 ≤ M.f i y) ∧
    ContDiff ℝ 2 M.g ∧
    M.g 0 = 0 ∧
    (∀ y, ∑ k, M.g y k = 0) ∧
    (∀ y k, (∀ l, 0 ≤ y l) → y k = 0 → 0 ≤ M.g y k) ∧
    ContDiff ℝ 1 M.f₀ ∧
    (∀ y, (∀ k, 0 ≤ y k) → 0 ≤ M.f₀ y) ∧
    0 < M.cv ∧
    (∀ i, 0 ≤ M.vmax i) ∧
    (∀ w, 0 ≤ M.supply w) ∧
    0 < M.ε ∧ 2 * M.ε < 7 ∧
    ContDiff ℝ 2 M.Dsmooth ∧
    (∀ w : ℕ, w < M.weeks → ∀ t ∈ Icc (7 * (w : ℝ) + M.ε / 2) (7 * ((w : ℝ) + 1) - M.ε / 2),
      M.Dsmooth t = ∑ m ∈ Finset.range (w + 1), M.supply m) ∧
    ∀ t ∈ Icc 0 M.horizon, 0 ≤ M.Dsmooth t

/-- **Admissible vaccination rates.** A control is measurable, nonnegative, and bounded on the
horizon: a representative of the source's class `L^∞([0, T]; ℝ^K_{≥0})`.

Source: L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in
Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025),
Proposition 1 (the controls `u ∈ L^∞([0, T]; ℝ^K_{≥0})`). -/
def Model.IsControl (M : Model K d) (u : ℝ → Fin K → ℝ) : Prop :=
  Measurable u ∧ (∀ t i, 0 ≤ u t i) ∧ ∃ C, ∀ t ∈ Icc 0 M.horizon, ∀ i, u t i ≤ C

/-- **Solutions of the controlled epidemic.** `(s, x, V)` solves

  `ṡ⁽ⁱ⁾ = -s⁽ⁱ⁾ fᵢ(x) - uᵢ s⁽ⁱ⁾`,  `ẋ⁽ⁱ⁾ = s⁽ⁱ⁾ fᵢ(x) e₁ + g(x⁽ⁱ⁾)`,  `V̇ = ∑ᵢ uᵢ nᵢ s⁽ⁱ⁾`

on `[0, T]` in integral (Carathéodory) form: `s`, `x` and `V` are continuous there and equal
their initial value plus the integral of the right-hand side. For a control that is measurable
and bounded this says exactly that the solution is absolutely continuous and satisfies the
equations almost everywhere.

Source: L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in
Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025), Section II,
system (1). -/
def Model.IsSolution (M : Model K d) (u s : ℝ → Fin K → ℝ) (x : ℝ → Fin K → Fin d → ℝ)
    (V : ℝ → ℝ) : Prop :=
  ContinuousOn s (Icc 0 M.horizon) ∧ ContinuousOn x (Icc 0 M.horizon) ∧
    ContinuousOn V (Icc 0 M.horizon) ∧
    ∀ t ∈ Icc 0 M.horizon,
      (∀ i, s t i = s 0 i - ∫ τ in (0 : ℝ)..t, (s τ i * M.f i (x τ) + u τ i * s τ i)) ∧
      (∀ i k, x t i k = x 0 i k + ∫ τ in (0 : ℝ)..t,
        (s τ i * M.f i (x τ) * (Pi.single M.first (1 : ℝ) : Fin d → ℝ) k + M.g (x τ i) k)) ∧
      V t = V 0 + ∫ τ in (0 : ℝ)..t, ∑ i, u τ i * M.n i * s τ i

/-- **The cost of a vaccination strategy.** `J = c_v V(T) + ∑ᵢ nᵢ ∫₀ᵀ f₀(x⁽ⁱ⁾)`: linear in the
total number of vaccinations and in the per-capita health cost.

Source: L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in
Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025), Section II,
cost (6). -/
noncomputable def Model.cost (M : Model K d) (x : ℝ → Fin K → Fin d → ℝ) (V : ℝ → ℝ) : ℝ :=
  M.cv * V M.horizon + ∑ i, M.n i * ∫ t in (0 : ℝ)..M.horizon, M.f₀ (x t i)

/-- **Admissible processes.** A control with its trajectory from the initial state
`(s₀, x₀, 0)`, meeting the mixed control-state constraint `0 ≤ uᵢ s⁽ⁱ⁾ ≤ vᵢᵐᵃˣ` and the pure
state constraint `V ≤ Dε` on `[0, T]`.

Source: L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in
Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025), Section II,
constraints (3) and (5), and Section III (`V(0) = 0`). -/
def Model.IsProcess (M : Model K d) (s₀ : Fin K → ℝ) (x₀ : Fin K → Fin d → ℝ)
    (u s : ℝ → Fin K → ℝ) (x : ℝ → Fin K → Fin d → ℝ) (V : ℝ → ℝ) : Prop :=
  M.IsControl u ∧ M.IsSolution u s x V ∧
    (∀ i, s 0 i = s₀ i) ∧ (∀ i k, x 0 i k = x₀ i k) ∧ V 0 = 0 ∧
    (∀ t ∈ Icc 0 M.horizon, ∀ i, 0 ≤ u t i * s t i ∧ u t i * s t i ≤ M.vmax i) ∧
    ∀ t ∈ Icc 0 M.horizon, V t ≤ M.Dsmooth t

/-- **Optimal processes.** An admissible process whose cost is least among the admissible
processes with the same initial state: a global minimiser of the source's problem (7).

Source: L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in
Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025), Section II,
problem (7). -/
def Model.IsOptimalProcess (M : Model K d) (s₀ : Fin K → ℝ) (x₀ : Fin K → Fin d → ℝ)
    (u s : ℝ → Fin K → ℝ) (x : ℝ → Fin K → Fin d → ℝ) (V : ℝ → ℝ) : Prop :=
  M.IsProcess s₀ x₀ u s x V ∧
    ∀ u' s' x' V', M.IsProcess s₀ x₀ u' s' x' V' → M.cost x V ≤ M.cost x' V'

/-- **Pontryagin multipliers of a process.** The multipliers of the source's maximum principle:
a scalar `λ₀ ≥ 0`, adjoints `ψˢ`, `ψˣ` and `ψⱽ` that are absolutely continuous on `[0, T]` and
solve, in integral form,

  `ψ̇ᵢˢ = (ψᵢˢ - ψ₁^{x⁽ⁱ⁾}) fᵢ(x) - ((ψⱽ - λ) nᵢ - ψᵢˢ) uᵢ + rᵢ uᵢ`,

  `ψ̇ₖ^{x⁽ⁱ⁾} = ∑ⱼ (ψⱼˢ - ψ₁^{x⁽ʲ⁾}) s⁽ʲ⁾ ∂fⱼ/∂xₖ⁽ⁱ⁾ - ∑ₗ ψₗ^{x⁽ⁱ⁾} ∂gₗ/∂xₖ + λ₀ nᵢ ∂f₀/∂xₖ`,

  `ψ̇ⱽ = 0`,

with `ψˢ(T) = ψˣ(T) = 0` and `ψⱽ(T) = -λ₀ c_v`; a state-constraint multiplier `λ` that is
constant on every interval where `V < Dε`, left-continuous on `(0, T)`, nonincreasing, with
`λ(T) = 0` (hence `λ ≥ 0`); and nonnegative measurable bounded multipliers `r`, `r'` of the
mixed constraint (the source's `rⱼ` and `r_{j+K}`) satisfying the stationarity and
complementarity conditions almost everywhere. The multipliers do not all vanish.

Source: L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in
Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025), Section III,
the conditions (10)-(14) and the properties (i)-(iii) of `λ`. -/
def Model.IsMultiplier (M : Model K d) (u s : ℝ → Fin K → ℝ) (x : ℝ → Fin K → Fin d → ℝ)
    (V : ℝ → ℝ) (lam₀ : ℝ) (ψs : ℝ → Fin K → ℝ) (ψx : ℝ → Fin K → Fin d → ℝ)
    (ψV lam : ℝ → ℝ) (r r' : ℝ → Fin K → ℝ) : Prop :=
  0 ≤ lam₀ ∧
    ContinuousOn ψs (Icc 0 M.horizon) ∧ ContinuousOn ψx (Icc 0 M.horizon) ∧
    ContinuousOn ψV (Icc 0 M.horizon) ∧
    Measurable lam ∧ Measurable r ∧ Measurable r' ∧
    (∀ t i, 0 ≤ r t i) ∧ (∀ t i, 0 ≤ r' t i) ∧
    (∃ C, ∀ t ∈ Icc 0 M.horizon, ∀ i, r t i ≤ C ∧ r' t i ≤ C) ∧
    (∀ t ∈ Icc 0 M.horizon,
      (∀ i, ψs t i = ψs 0 i + ∫ τ in (0 : ℝ)..t,
        ((ψs τ i - ψx τ i M.first) * M.f i (x τ) -
          ((ψV τ - lam τ) * M.n i - ψs τ i) * u τ i + r τ i * u τ i)) ∧
      (∀ i k, ψx t i k = ψx 0 i k + ∫ τ in (0 : ℝ)..t,
        ((∑ j, (ψs τ j - ψx τ j M.first) * s τ j *
            fderiv ℝ (M.f j) (x τ) (Pi.single i (Pi.single k 1))) -
          (∑ l, ψx τ i l * fderiv ℝ (fun y => M.g y l) (x τ i) (Pi.single k 1)) +
          lam₀ * M.n i * fderiv ℝ M.f₀ (x τ i) (Pi.single k 1))) ∧
      ψV t = ψV 0) ∧
    (∀ i, ψs M.horizon i = 0) ∧ (∀ i k, ψx M.horizon i k = 0) ∧
    ψV M.horizon = -(lam₀ * M.cv) ∧
    lam M.horizon = 0 ∧ AntitoneOn lam (Icc 0 M.horizon) ∧
    (∀ t ∈ Ioo 0 M.horizon, ContinuousWithinAt lam (Iic t) t) ∧
    (∀ a b, 0 ≤ a → a ≤ b → b ≤ M.horizon → (∀ t ∈ Icc a b, V t < M.Dsmooth t) →
      ∀ t ∈ Icc a b, lam t = lam a) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 M.horizon), ∀ j,
      ((ψV t - lam t) * M.n j - ψs t j) * s t j = r t j * s t j - r' t j) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 M.horizon), ∀ j,
      r t j * (u t j * s t j - M.vmax j) = 0 ∧ r' t j * u t j = 0) ∧
    ¬(lam₀ = 0 ∧ ∀ t ∈ Icc 0 M.horizon,
      (∀ i, ψs t i = 0) ∧ (∀ i k, ψx t i k = 0) ∧ ψV t = 0 ∧ lam t = 0)

/-- **The linear model of the source's Assumption 1.** The forces of infection are linear with
nonnegative gradients `βᵢⱼ = ∇_{x⁽ⁱ⁾} fⱼ`, the health cost is linear with nonnegative gradient
`c = ∇f₀`, the progression is linear with Metzler Jacobian `G = Dg`, and vaccination reaches a
cost-bearing stage: some stage `l` with `c l > 0` is reachable from the stage `e₁` that new
infections enter, along stages `a` to `b` with `G b a > 0`.

Source: L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in
Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025),
Assumption 1(a) to 1(d) and Remark 2. -/
def Model.IsLinearData (M : Model K d) (β : Fin K → Fin K → Fin d → ℝ) (c : Fin d → ℝ)
    (G : Fin d → Fin d → ℝ) : Prop :=
  (∀ j y, M.f j y = ∑ i, ∑ k, β i j k * y i k) ∧
    (∀ i j k, 0 ≤ β i j k) ∧
    (∀ y, M.f₀ y = ∑ k, c k * y k) ∧ (∀ k, 0 ≤ c k) ∧
    (∀ y k, M.g y k = ∑ l, G k l * y l) ∧
    (∀ k l, k ≠ l → 0 ≤ G k l) ∧
    ∃ l, 0 < c l ∧ Relation.ReflTransGen (fun a b => 0 < G b a) M.first l

/-- **Weekly bang-bang structure of optimal vaccination with linear costs and supply
constraints** (Moschen and Aronna). For the metapopulation vaccination model `M` with
admissible data, susceptible initial fractions `s₀ > 0` and nonnegative initial stages `x₀`:

1. (Proposition 1) Every admissible control has exactly one trajectory on `[0, T]` from the
   given initial state; it stays in the nonnegative orthant, and its susceptible fractions are
   bounded below by positive constants `lᵢ`.
2. (Proposition 2) If the susceptible fractions of the admissible processes have a common
   positive lower bound, as the proof of Proposition 2 uses at (4), then the problem (7) has a
   global minimiser.
3. (Proposition 3) If `Dε > 0` on `[0, T]`, as the proof of Proposition 3 uses, then every
   Pontryagin multiplier of an optimal process is normal: `λ₀ > 0`.
4. (Lemma 1, Theorems 1 and 2) Assume in addition the source's Assumption 1: `fⱼ`, `f₀` and `g`
   are linear with `βᵢⱼ ≥ 0`, `∇f₀ ≥ 0` and `Dg` Metzler, and vaccination reaches a
   cost-bearing stage. Let `(s, x, V, u)` be an optimal process with `fᵢ(x(t)) > 0`, and let
   `(ψˢ, ψˣ, ψⱽ, λ, r, r')` be a normalized multiplier of it (`λ₀ = 1`). Then:
   * (Lemma 1, shadow prices) `ψ₁^{x⁽ⁱ⁾}(t) < ψᵢˢ(t) < 0`, `ψ̇ᵢˢ(t) > 0` and
     `ψ̇₁^{x⁽ⁱ⁾}(t) ≥ 0` for every `t ∈ [0, T)`: a newly infected individual costs more than a
     susceptible one, and both shadow prices relax towards zero.
   * (Theorem 1, no singular arcs) On a week window `W_{w,ε}` there is no open interval on
     which `0 < uᵢ s⁽ⁱ⁾ < vᵢᵐᵃˣ` almost everywhere, so each group is vaccinated either at full
     capacity or not at all.
   * (Theorem 2, one switch per week) On each week window there is a switching time `τ` with
     `uᵢ s⁽ⁱ⁾ = vᵢᵐᵃˣ` almost everywhere before `τ` and `uᵢ = 0` almost everywhere from `τ` on,
     and `τ` is at or before every time of the window at which the stock is exhausted
     (`V = Dε`). So vaccination that happens during a week started at the beginning of the
     week, once it stops it stays off for the rest of the week, and it stops as soon as the
     stock is exhausted.

Items 2 and 3 carry the hypotheses that the source's proofs use and its statements leave out;
without them the claims are false, as the module documentation shows.

Source: L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in
Metapopulation Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025),
Propositions 1-3, Lemma 1, Theorem 1 and Theorem 2; published as IEEE Control Systems Letters 9
(2025), 492-497, <https://doi.org/10.1109/lcsys.2025.3575227>. -/
theorem_wanted weekly_bang_bang_optimal_vaccination (M : Model K d) (hM : M.IsAdmissible)
    (s₀ : Fin K → ℝ) (x₀ : Fin K → Fin d → ℝ) (hs₀ : ∀ i, 0 < s₀ i) (hx₀ : ∀ i k, 0 ≤ x₀ i k) :
    (∀ u, M.IsControl u →
        (∃ s x V, M.IsSolution u s x V ∧ (∀ i, s 0 i = s₀ i) ∧ (∀ i k, x 0 i k = x₀ i k) ∧
          V 0 = 0) ∧
        ∀ s x V, M.IsSolution u s x V → (∀ i, s 0 i = s₀ i) → (∀ i k, x 0 i k = x₀ i k) →
          V 0 = 0 →
          (∀ t ∈ Icc 0 M.horizon, (∀ i, 0 ≤ s t i) ∧ (∀ i k, 0 ≤ x t i k) ∧ 0 ≤ V t) ∧
            (∃ l : Fin K → ℝ, (∀ i, 0 < l i) ∧ ∀ t ∈ Icc 0 M.horizon, ∀ i, l i ≤ s t i) ∧
            ∀ s' x' V', M.IsSolution u s' x' V' → (∀ i, s' 0 i = s₀ i) →
              (∀ i k, x' 0 i k = x₀ i k) → V' 0 = 0 →
              ∀ t ∈ Icc 0 M.horizon,
                (∀ i, s t i = s' t i) ∧ (∀ i k, x t i k = x' t i k) ∧ V t = V' t) ∧
    ((∃ l : Fin K → ℝ, (∀ i, 0 < l i) ∧ ∀ u s x V, M.IsProcess s₀ x₀ u s x V →
        ∀ t ∈ Icc 0 M.horizon, ∀ i, l i ≤ s t i) →
      ∃ u s x V, M.IsOptimalProcess s₀ x₀ u s x V) ∧
    ((∀ t ∈ Icc 0 M.horizon, 0 < M.Dsmooth t) →
      ∀ u s x V lam₀ ψs ψx ψV lam r r', M.IsOptimalProcess s₀ x₀ u s x V →
        M.IsMultiplier u s x V lam₀ ψs ψx ψV lam r r' → 0 < lam₀) ∧
    ∀ β c G, M.IsLinearData β c G →
      ∀ u s x V ψs ψx ψV lam r r', M.IsOptimalProcess s₀ x₀ u s x V →
        M.IsMultiplier u s x V 1 ψs ψx ψV lam r r' →
        (∀ i, ∀ t ∈ Icc 0 M.horizon, 0 < M.f i (x t)) →
        (∀ i, ∀ t ∈ Ico 0 M.horizon, ψx t i M.first < ψs t i ∧ ψs t i < 0) ∧
        (∀ i, ∀ t ∈ Ico 0 M.horizon, ∃ a,
          HasDerivWithinAt (fun τ => ψs τ i) a (Icc 0 M.horizon) t ∧ 0 < a) ∧
        (∀ i, ∀ t ∈ Ico 0 M.horizon, ∃ b,
          HasDerivWithinAt (fun τ => ψx τ i M.first) b (Icc 0 M.horizon) t ∧ 0 ≤ b) ∧
        (∀ i w, w < M.weeks → ∀ t₁ t₂ : ℝ, t₁ < t₂ → Ioo t₁ t₂ ⊆ M.weekWindow w →
          ¬∀ᵐ t ∂volume.restrict (Ioo t₁ t₂),
            0 < u t i * s t i ∧ u t i * s t i < M.vmax i) ∧
        ∀ i w, w < M.weeks → ∃ τ ∈ M.weekWindow w,
          (∀ᵐ t ∂volume.restrict (M.weekWindow w ∩ Iio τ), u t i * s t i = M.vmax i) ∧
          (∀ᵐ t ∂volume.restrict (M.weekWindow w ∩ Ici τ), u t i = 0) ∧
          ∀ t ∈ M.weekWindow w, V t = M.Dsmooth t → τ ≤ t

end WantedExt.Biology.Epidemiology.WeeklyBangBangVaccinationWanted
