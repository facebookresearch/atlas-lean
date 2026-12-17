/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The metapopulation vaccination model of Moschen and Aronna

A population is split into `K` groups (regions or ages) of sizes `n i > 0`. In group `i`,
`s t i` is the susceptible fraction, `x t i : Fin d → ℝ` the fractions in the other disease
stages, and `V t` the total vaccinated population. Vaccination at rate `u t i ≥ 0` moves
susceptibles out of `s`:

  `ṡ⁽ⁱ⁾ = -s⁽ⁱ⁾ fᵢ(x) - uᵢ s⁽ⁱ⁾`,  `ẋ⁽ⁱ⁾ = s⁽ⁱ⁾ fᵢ(x) e₁ + g(x⁽ⁱ⁾)`,  `V̇ = ∑ᵢ uᵢ nᵢ s⁽ⁱ⁾`,

under the mixed control-state constraint `0 ≤ uᵢ s⁽ⁱ⁾ ≤ vᵢᵐᵃˣ` and the pure state constraint
`V ≤ Dε` given by a smoothed cumulative weekly supply, with the cost
`J[u] = c_v V(T) + ∑ᵢ nᵢ ∫₀ᵀ f₀(x⁽ⁱ⁾)`.

## Main definitions

* `Model`: the data of the model, its constraints and its cost.
* `Model.horizon`, `Model.weekWindow`: the horizon `T = 7 * weeks` and the week windows
  `W_{w,ε} = [7w + ε, 7(w+1) - ε]`.
* `Model.IsAdmissible`: the standing assumptions on the data.
* `Model.IsControl`, `Model.IsSolution`, `Model.cost`: admissible vaccination rates, solutions of
  the controlled epidemic in integral form, and the cost of a strategy.
* `Model.IsProcess`, `Model.IsOptimalProcess`: admissible processes and global minimisers.
* `Model.IsMultiplier`: the Pontryagin multipliers of a process.
* `Model.IsLinearData`: the linear data of the source's Assumption 1.

## References

* L. M. Moschen and M. S. Aronna, *Bang-Bang Optimal Control of Vaccination in Metapopulation
  Epidemics with Linear Cost Structures*, arXiv:2503.15154v4 (2025), Sections II and III,
  Assumption 1 and Remark 2. <https://doi.org/10.48550/arXiv.2503.15154>
-/

@[expose] public section

namespace MathlibExt.Biology.Epidemiology.WeeklyBangBangVaccination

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

end MathlibExt.Biology.Epidemiology.WeeklyBangBangVaccination
