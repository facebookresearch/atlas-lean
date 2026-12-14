/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

namespace WantedExt.Economics.CapitalResourceDirectedTechnicalChangeWanted

/-- Paths of the economy (real-valued extensions of paths on nonnegative time):
output `Y`, capital `K`, resource extraction `R`, resource stock `H`, numbers of capital
and resource varieties `n` and `m`, the capital- and resource-intensive goods `capitalGood`
and `resourceGood`, rental rate `r`, resource price `q`, output price `outputPrice`; for capital
variety `j` at time `t` its output `capitalVariety t j`, input `capitalInput t j` and price
`capitalPrice t j`, likewise `resourceVariety`, `resourceInput` and `resourcePrice` for resource
varieties; and a set `otherEndogenous` of further endogenous paths. -/
structure EconomyPath where
  Y : ℝ → ℝ
  K : ℝ → ℝ
  R : ℝ → ℝ
  H : ℝ → ℝ
  n : ℝ → ℝ
  m : ℝ → ℝ
  capitalGood : ℝ → ℝ
  resourceGood : ℝ → ℝ
  r : ℝ → ℝ
  q : ℝ → ℝ
  outputPrice : ℝ → ℝ
  capitalVariety : ℝ → ℝ → ℝ
  resourceVariety : ℝ → ℝ → ℝ
  capitalInput : ℝ → ℝ → ℝ
  resourceInput : ℝ → ℝ → ℝ
  capitalPrice : ℝ → ℝ → ℝ
  resourcePrice : ℝ → ℝ → ℝ
  otherEndogenous : Set (ℝ → ℝ)

/-- The final-output CES aggregator
$\big(\gamma a^{(\sigma-1)/\sigma} + (1-\gamma) b^{(\sigma-1)/\sigma}\big)^{\sigma/(\sigma-1)}$
of goods `a` and `b`, used on positive goods. -/
noncomputable def ces (γ σ a b : ℝ) : ℝ :=
  (γ * a ^ ((σ - 1) / σ) + (1 - γ) * b ^ ((σ - 1) / σ)) ^ (σ / (σ - 1))

/-- The CES aggregator $\big(\int_0^v y(j)^\beta\,dj\big)^{1/\beta}$ of a continuum
of intermediate varieties $j \in [0, v]$ with quantities $y(j)$. -/
noncomputable def varietyAggregate (β v : ℝ) (y : ℝ → ℝ) : ℝ :=
  (∫ j in (0 : ℝ)..v, (y j) ^ β) ^ (1 / β)

/-- Capital or resource augmentation $v(t)^{(1-\beta)/\beta}$ from the number
of varieties $v(t)$. -/
noncomputable def augmentation (β : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (v t) ^ ((1 - β) / β)

/-- The intensive-output function
$f(x) = \big(\gamma x^{(\sigma-1)/\sigma} + 1 - \gamma\big)^{\sigma/(\sigma-1)}$
of the augmented ratio $x$. -/
noncomputable def intensiveOutput (γ σ x : ℝ) : ℝ :=
  (γ * x ^ ((σ - 1) / σ) + 1 - γ) ^ (σ / (σ - 1))

/-- The augmented capital–resource ratio $N(t) K(t) / (M(t) R(t))$,
with $N = n^{(1-\beta)/\beta}$ and $M = m^{(1-\beta)/\beta}$. -/
noncomputable def augmentedRatio (β : ℝ) (p : EconomyPath) (t : ℝ) : ℝ :=
  augmentation β p.n t * p.K t / (augmentation β p.m t * p.R t)

/-- The proportional growth rate $\dot z(t)/z(t)$, the derivative taken within
nonnegative time (the right derivative at zero); uses require differentiability and
a nonzero level. -/
noncomputable def growthRate (z : ℝ → ℝ) (t : ℝ) : ℝ :=
  derivWithin z (Set.Ici 0) t / z t

/-- The rate of capital-augmenting technical progress: the growth rate
of $n(t)^{(1-\beta)/\beta}$. -/
noncomputable def capitalProgress (β : ℝ) (p : EconomyPath) (t : ℝ) : ℝ :=
  growthRate (augmentation β p.n) t

/-- The rate of resource-augmenting technical progress: the growth rate
of $m(t)^{(1-\beta)/\beta}$. -/
noncomputable def resourceProgress (β : ℝ) (p : EconomyPath) (t : ℝ) : ℝ :=
  growthRate (augmentation β p.m) t

/-- Discounted revenue $\int_0^\infty q(t) A(t) e^{-\int_0^t r(s)\,ds}\,dt$ from
costless extraction $A$; the equilibrium conditions require the discount integral and
this infinite-horizon integral to exist. -/
noncomputable def discountedRevenue (r q A : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), q t * A t * Real.exp (-(∫ s in (0 : ℝ)..t, r s))

/-- Admissible extraction for initial stock $H_0$: $A(t) \ge 0$ for $t \ge 0$,
$A$ integrable on $(0, \infty)$ with $\int_0^\infty A\,dt \le H_0$, and finite present value:
$q(t) A(t) e^{-\int_0^t r(s)\,ds}$ integrable on $(0, \infty)$. -/
def AdmissibleExtraction (H₀ : ℝ) (r q A : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ A t) ∧
  MeasureTheory.IntegrableOn A (Set.Ioi 0) ∧
  (∫ t in Set.Ioi (0 : ℝ), A t) ≤ H₀ ∧
  MeasureTheory.IntegrableOn
    (fun t => q t * A t * Real.exp (-(∫ s in (0 : ℝ)..t, r s))) (Set.Ioi 0)

/-- The production-side equilibrium conditions at every time $t \ge 0$:
$0 < \gamma < 1$, $0 < \beta < 1$, $0 < \sigma < 1$; $K$, $R$, $n$, $m$, both goods, $r$ and
$q$ positive and $H \ge 0$; output is `ces` of the two goods, each good the `varietyAggregate`
of its varieties on $[0, n(t)]$ or $[0, m(t)]$; each variety's output is nonnegative, its input
equals its output and its price is $r/\beta$ or $q/\beta$; capital inputs integrate to $K(t)$
and resource inputs to $R(t)$; $\dot H = -R$; $R$ is admissible (`AdmissibleExtraction` with
stock $H(0)$) and maximizes `discountedRevenue` among admissible paths; the output price is $1$;
with augmentations $N$, $M$, augmented ratio $x$ and intensive output $f$:
$Y = \mathrm{ces}(\gamma, \sigma, NK, MR)$, $f(x) = Y/(MR)$, $r = \beta N f'(x)$,
$q = \beta M (1-\gamma) f(x)^{1/\sigma}$ and $\dot q/q = r$; the variety and input integrals
are interval-integrable, $r$ is interval-integrable on each $[0, t]$, $f$ is differentiable
at $x(t)$, and $q$, $N$, $M$ are differentiable within nonnegative time. -/
structure ProductionConditions (γ β σ : ℝ) (p : EconomyPath) : Prop where
  gamma_bounds : 0 < γ ∧ γ < 1
  beta_bounds : 0 < β ∧ β < 1
  sigma_bounds : 0 < σ ∧ σ < 1
  interior : ∀ t ∈ Set.Ici (0 : ℝ),
    0 < p.K t ∧ 0 < p.R t ∧ 0 < p.n t ∧ 0 < p.m t ∧
    0 < p.capitalGood t ∧ 0 < p.resourceGood t ∧ 0 < p.r t ∧ 0 < p.q t
  stock_nonnegative : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ p.H t
  final_output : ∀ t ∈ Set.Ici (0 : ℝ),
    p.Y t = ces γ σ (p.capitalGood t) (p.resourceGood t)
  capital_integrable : ∀ t ∈ Set.Ici (0 : ℝ),
    IntervalIntegrable (fun j => (p.capitalVariety t j) ^ β)
      MeasureTheory.volume 0 (p.n t)
  resource_integrable : ∀ t ∈ Set.Ici (0 : ℝ),
    IntervalIntegrable (fun j => (p.resourceVariety t j) ^ β)
      MeasureTheory.volume 0 (p.m t)
  capital_aggregate : ∀ t ∈ Set.Ici (0 : ℝ),
    p.capitalGood t = varietyAggregate β (p.n t) (p.capitalVariety t)
  resource_aggregate : ∀ t ∈ Set.Ici (0 : ℝ),
    p.resourceGood t = varietyAggregate β (p.m t) (p.resourceVariety t)
  capital_monopolies : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j ∈ Set.Icc 0 (p.n t),
    0 ≤ p.capitalVariety t j ∧
    p.capitalInput t j = p.capitalVariety t j ∧ p.capitalPrice t j = p.r t / β
  resource_monopolies : ∀ t ∈ Set.Ici (0 : ℝ), ∀ j ∈ Set.Icc 0 (p.m t),
    0 ≤ p.resourceVariety t j ∧
    p.resourceInput t j = p.resourceVariety t j ∧ p.resourcePrice t j = p.q t / β
  capital_input_integrable : ∀ t ∈ Set.Ici (0 : ℝ),
    IntervalIntegrable (p.capitalInput t) MeasureTheory.volume 0 (p.n t)
  resource_input_integrable : ∀ t ∈ Set.Ici (0 : ℝ),
    IntervalIntegrable (p.resourceInput t) MeasureTheory.volume 0 (p.m t)
  capital_clearing : ∀ t ∈ Set.Ici (0 : ℝ),
    (∫ j in (0 : ℝ)..p.n t, p.capitalInput t j) = p.K t
  resource_clearing : ∀ t ∈ Set.Ici (0 : ℝ),
    (∫ j in (0 : ℝ)..p.m t, p.resourceInput t j) = p.R t
  stock_law : ∀ t ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt p.H (-p.R t) (Set.Ici 0) t
  discount_integrable : ∀ t ∈ Set.Ici (0 : ℝ),
    IntervalIntegrable p.r MeasureTheory.volume 0 t
  extraction_admissible : AdmissibleExtraction (p.H 0) p.r p.q p.R
  extraction_optimal : IsGreatest
    (discountedRevenue p.r p.q '' {A | AdmissibleExtraction (p.H 0) p.r p.q A})
    (discountedRevenue p.r p.q p.R)
  numeraire : ∀ t ∈ Set.Ici (0 : ℝ), p.outputPrice t = 1
  augmented_output : ∀ t ∈ Set.Ici (0 : ℝ),
    p.Y t = ces γ σ (augmentation β p.n t * p.K t)
      (augmentation β p.m t * p.R t)
  intensive_identity : ∀ t ∈ Set.Ici (0 : ℝ),
    intensiveOutput γ σ (augmentedRatio β p t) =
      p.Y t / (augmentation β p.m t * p.R t)
  intensive_differentiable : ∀ t ∈ Set.Ici (0 : ℝ),
    DifferentiableAt ℝ (intensiveOutput γ σ) (augmentedRatio β p t)
  rental_rate : ∀ t ∈ Set.Ici (0 : ℝ),
    p.r t = β * augmentation β p.n t *
      deriv (intensiveOutput γ σ) (augmentedRatio β p t)
  resource_price : ∀ t ∈ Set.Ici (0 : ℝ),
    p.q t = β * augmentation β p.m t * (1 - γ) *
      (intensiveOutput γ σ (augmentedRatio β p t)) ^ (1 / σ)
  price_differentiable : ∀ t ∈ Set.Ici (0 : ℝ),
    DifferentiableWithinAt ℝ p.q (Set.Ici 0) t
  hotelling : ∀ t ∈ Set.Ici (0 : ℝ), growthRate p.q t = p.r t
  capital_progress_differentiable : ∀ t ∈ Set.Ici (0 : ℝ),
    DifferentiableWithinAt ℝ (augmentation β p.n) (Set.Ici 0) t
  resource_progress_differentiable : ∀ t ∈ Set.Ici (0 : ℝ),
    DifferentiableWithinAt ℝ (augmentation β p.m) (Set.Ici 0) t

/-- A finite constant proportional growth rate on the times when a path is active.
The derivative is taken within nonnegative time for the real-valued extension. -/
def ConstantGrowthOn (z : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ g : ℝ, ∀ t ∈ S, z t ≠ 0 ∧ HasDerivWithinAt z (g * z t) (Set.Ici 0) t

/-- The aggregate endogenous levels: $Y$, $K$, $R$, $H$, $n$, $m$, the two goods,
$r$, $q$, the output price, the augmentations $n^{(1-\beta)/\beta}$ and $m^{(1-\beta)/\beta}$,
the augmented ratio $x$ and the intensive output $f(x)$. -/
noncomputable def aggregatePaths (γ β σ : ℝ) (p : EconomyPath) : Set (ℝ → ℝ) :=
  {p.Y, p.K, p.R, p.H, p.n, p.m, p.capitalGood, p.resourceGood,
    p.r, p.q, p.outputPrice, augmentation β p.n, augmentation β p.m, augmentedRatio β p,
    fun t => intensiveOutput γ σ (augmentedRatio β p t)}

/-- Every aggregate and additional endogenous level has a finite constant growth
rate; each individual variety's
output, input and price does so on its active times, with a rate allowed to depend
on the variety. Derived growth rates themselves are rates, not additional levels. -/
def BalancedGrowthConditions (γ β σ : ℝ) (p : EconomyPath) : Prop :=
  (∀ z ∈ aggregatePaths γ β σ p ∪ p.otherEndogenous,
    ConstantGrowthOn z (Set.Ici 0)) ∧
  (∀ j : ℝ, 0 ≤ j → ∀ z ∈
    ({fun t => p.capitalVariety t j, fun t => p.capitalInput t j,
      fun t => p.capitalPrice t j} : Set (ℝ → ℝ)),
    ConstantGrowthOn z {t | 0 ≤ t ∧ j ≤ p.n t}) ∧
  (∀ j : ℝ, 0 ≤ j → ∀ z ∈
    ({fun t => p.resourceVariety t j, fun t => p.resourceInput t j,
      fun t => p.resourcePrice t j} : Set (ℝ → ℝ)),
    ConstantGrowthOn z {t | 0 ≤ t ∧ j ≤ p.m t})

/-- Specify the capital–resource economy with directed technical change of
Corrado Di Maria and Simone Valente, "Hicks meets Hotelling: the direction of technical
change in capital–resource economies", Environment and Development Economics
13(6) (2008), 691–717, https://doi.org/10.1017/S1355770X08004567,
Section 3, equations (3)–(20), and the definition of balanced growth immediately
before Proposition 1 (p. 701).

The first predicate is exactly the production-side conditions: CES final
and variety output, linear patent-monopoly technologies and prices, market
clearing, costless finite-stock extraction maximizing discounted revenue,
numeraire output, time-varying varieties, augmentation, intensive output, factor
prices and the Hotelling rule. Capital and resource progress are the growth
rates of `augmentation β p.n` and `augmentation β p.m`.

The second predicate is balanced growth: the first predicate, the supplied
remaining competitive-equilibrium conditions `C`, and finite constant growth
of every endogenous level. Thus full competitive equilibrium is represented by
the conjunction of the production predicate and `C`; household and research
equations are supplied through `C`. No existence claim for equilibrium paths is
made. `otherEndogenous` lists every additional endogenous level used by `C`.
Time is nonnegative, $0 < \gamma < 1$, $0 < \beta < 1$ and $0 < \sigma < 1$.
Capital, extraction, numbers of varieties, goods and factor prices are positive;
individual variety outputs and inputs and resource stocks are nonnegative.
All displayed integrals are integrable.
Extraction is optimized over nonnegative feasible paths with finite present
value. Time derivatives are within nonnegative time; individual varieties use
real-valued extensions and impose growth only at active times. Balanced-growth
levels are nonzero so proportional growth is defined. -/
def_wanted capitalResourceDirectedTechnicalChange (γ β σ : ℝ)
    (C : EconomyPath → Prop) :
    { predicates : (EconomyPath → Prop) × (EconomyPath → Prop) //
      (∀ p, predicates.1 p ↔ ProductionConditions γ β σ p) ∧
      (∀ p, predicates.2 p ↔ predicates.1 p ∧ C p ∧ BalancedGrowthConditions γ β σ p) }

/-- A path for the discrete-time finite-energy growth model: consumption `c`, capital `k`,
output `y`, fossil-energy use `e`, remaining stock `R`, and the capital- and energy-saving
technology levels `A` and `Ae`. -/
structure FiniteEnergyGrowthPath where
  c : ℕ → ℝ
  k : ℕ → ℝ
  y : ℕ → ℝ
  e : ℕ → ℝ
  R : ℕ → ℝ
  A : ℕ → ℝ
  Ae : ℕ → ℝ

/-- The data specified by the finite-energy growth model, including the two technology regimes
and the two constant-growth concepts. -/
structure FiniteEnergyGrowthData where
  utility : ℝ → ℝ
  production : ℝ → ℝ → ℝ
  utilityValue : FiniteEnergyGrowthPath → EReal → Prop
  IsFeasible : FiniteEnergyGrowthPath → Prop
  IsOptimal : (FiniteEnergyGrowthPath → Prop) → FiniteEnergyGrowthPath → Prop
  IsExogenousTechnology : ℝ → ℝ → FiniteEnergyGrowthPath → Prop
  IsDirectedTechnology : (ℝ → ℝ → ℝ) → FiniteEnergyGrowthPath → Prop
  IsDirectedByResearch :
    (ℝ → ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℕ → ℝ) → FiniteEnergyGrowthPath → Prop
  energyIncomeShare : FiniteEnergyGrowthPath → ℕ → ℝ
  IsACGP : (FiniteEnergyGrowthPath → Prop) → FiniteEnergyGrowthPath → Prop
  IsEBGP : (FiniteEnergyGrowthPath → Prop) → FiniteEnergyGrowthPath → Prop

/-- The paths whose growth is part of the model's constant-growth classifications. -/
def finiteEnergyGrowthVariables (p : FiniteEnergyGrowthPath) : Set (ℕ → ℝ) :=
  {p.c, p.k, p.y, p.e, p.R, p.A, p.Ae}

/-- A path has asymptotic growth factor `g` when it is eventually nonzero and its
one-period gross growth factor tends to `g`. -/
def HasAsymptoticGrowth (z : ℕ → ℝ) (g : ℝ) : Prop :=
  (∀ᶠ t in Filter.atTop, z t ≠ 0) ∧
    Filter.Tendsto (fun t : ℕ => z (t + 1) / z t) Filter.atTop (nhds g)

/-- A path has exact growth factor `g` at every date. -/
def HasExactGrowth (z : ℕ → ℝ) (g : ℝ) : Prop :=
  ∀ t : ℕ, z (t + 1) = g * z t

/-- The source's conditions on a directed-technology menu: positivity, strict increase in either
positive argument, constant returns to scale, quasiconcavity, and twice continuous differentiability
on the positive orthant. -/
def IsInputSavingTechnologyMenu (G : ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, 0 < x → 0 < y → 0 < G x y) ∧
  (∀ y ∈ Set.Ioi (0 : ℝ), StrictMonoOn (fun x => G x y) (Set.Ioi 0)) ∧
  (∀ x ∈ Set.Ioi (0 : ℝ), StrictMonoOn (G x) (Set.Ioi 0)) ∧
  (∀ scale x y : ℝ, 0 < scale → 0 < x → 0 < y →
    G (scale * x) (scale * y) = scale * G x y) ∧
  (∀ x₁ x₂ y₁ y₂ a : ℝ, 0 < x₁ → 0 < x₂ → 0 < y₁ → 0 < y₂ →
    a ∈ Set.Icc 0 1 →
      min (G x₁ x₂) (G y₁ y₂) ≤
        G (a * x₁ + (1 - a) * y₁) (a * x₂ + (1 - a) * y₂)) ∧
  ContDiffOn ℝ 2 (fun q : ℝ × ℝ => G q.1 q.2) (Set.Ioi 0 ×ˢ Set.Ioi 0)

/-- **Growth with a finite energy resource and input-saving technology.**

For `β ∈ (0, 1)`, `σ > 0`, `α ∈ (0, 1)`, `γ ∈ (0, 1)`, positive `ε ≠ 1`,
`δ ∈ (0, 1)` and initial fossil stock `R₀ ≥ 0`, this specifies the planner's
finite-energy growth model. Utility is CRRA, with `log c` at `σ = 1`. Production is the
nested CES function of the capital composite `Aₜ kₜ ^ α` and effective energy `Aeₜ eₜ`.
Feasible paths have positive consumption and technology, nonnegative capital, output,
energy use and resource stock, obey the resource constraint and the stock law, and have
summable extraction bounded by `R₀`. When `ε < 1`, production is set to zero if either CES
input is zero, matching the continuous boundary value for essential inputs rather than
Mathlib's convention for zero to a negative real power. Lifetime utility is the extended-real
limit of its chronological discounted partial sums. An optimal path maximizes this value among
paths satisfying the supplied technology regime with the same initial capital and technology
levels; no existence assertion is made.

Exogenous technology has `Aₜ = gA ^ t` and `Aeₜ = gAe ^ t` for positive finite growth
factors. Directed technology uses a positive, twice continuously differentiable, strictly
increasing, constant-returns, quasiconcave menu `G` on the positive orthant and satisfies
`G (Aₜ₊₁ / Aₜ) (Aeₜ₊₁ / Aeₜ) = 1`. The source writes this frontier as `G = 0`; level one is
the normalized positive homogeneous representation used here, because a degree-one homogeneous
zero level would be a ray rather than the intended trade-off. Its research-share parametrization
has `nₜ ∈ [0, 1]`, `Aₜ₊₁ / Aₜ = f (nₜ)` and `Aeₜ₊₁ / Aeₜ = fe (1 - nₜ)`.
The energy income share is effective energy times the second marginal product, divided by
output.

An asymptotic constant growth path is an optimal path on which every model variable has an
asymptotic constant gross growth factor and `β * gc ^ (1 - σ) < 1` for consumption's factor.
An exact balanced growth path is such a path with exact constant growth at every date,
capital, consumption and output sharing one factor, and a constant energy income share in
`(0, 1)`. Global planner optimality is the formal version of the source's solution of the
planner's optimality and transversality conditions. No claim is made that all limit behaviour
has one of these forms.

Source: [J. Hassler, P. Krusell and C. Olovsson, *Directed Technical Change as a Response
to Natural Resource Scarcity* (equation (1); Section IV.A, equations (4)--(6) and the ACGP
and EBGP definitions, pp. 3049--3051; Section IV.B, equations (7)--(10),
pp. 3052--3055)][hassler2021directed]. -/
def_wanted finiteEnergyInputSavingGrowthModel
    (β σ α γ ε δ R₀ : ℝ)
    (hβ : β ∈ Set.Ioo 0 1) (hσ : 0 < σ) (hα : α ∈ Set.Ioo 0 1)
    (hγ : γ ∈ Set.Ioo 0 1) (hε : 0 < ε) (hε_ne : ε ≠ 1)
    (hδ : δ ∈ Set.Ioo 0 1) (hR₀ : 0 ≤ R₀) :
    { data : FiniteEnergyGrowthData //
      (∀ c : ℝ, 0 < c →
        data.utility c = if σ = 1 then Real.log c else (c ^ (1 - σ) - 1) / (1 - σ)) ∧
      (∀ x z : ℝ, 0 ≤ x → 0 ≤ z →
        data.production x z =
          if ε < 1 ∧ (x = 0 ∨ z = 0) then 0
          else
            ((1 - γ) * x ^ ((ε - 1) / ε) + γ * z ^ ((ε - 1) / ε)) ^
              (ε / (ε - 1))) ∧
      (∀ p : FiniteEnergyGrowthPath, data.IsFeasible p ↔
        p.R 0 = R₀ ∧
        (∀ t : ℕ, 0 < p.c t ∧ 0 ≤ p.k t ∧ 0 ≤ p.y t ∧ 0 ≤ p.e t ∧
          0 ≤ p.R t ∧ 0 < p.A t ∧ 0 < p.Ae t) ∧
        (∀ t : ℕ,
          p.y t = data.production (p.A t * p.k t ^ α) (p.Ae t * p.e t) ∧
          p.c t + p.k (t + 1) = p.y t + (1 - δ) * p.k t ∧
          p.R (t + 1) = p.R t - p.e t) ∧
        Summable p.e ∧ (∑' t : ℕ, p.e t) ≤ R₀) ∧
      (∀ p v, data.utilityValue p v ↔
        Filter.Tendsto
          (fun T : ℕ => ((∑ t ∈ Finset.range T, β ^ t * data.utility (p.c t) : ℝ) :
            EReal)) Filter.atTop (nhds v)) ∧
      (∀ tech p, data.IsOptimal tech p ↔
        data.IsFeasible p ∧ tech p ∧ ∃ v : EReal, data.utilityValue p v ∧
          IsMaxOn (fun q : FiniteEnergyGrowthPath × EReal => q.2)
            {q | data.IsFeasible q.1 ∧ tech q.1 ∧ q.1.k 0 = p.k 0 ∧
              q.1.A 0 = p.A 0 ∧ q.1.Ae 0 = p.Ae 0 ∧ data.utilityValue q.1 q.2}
            (p, v)) ∧
      (∀ gA gAe p, data.IsExogenousTechnology gA gAe p ↔
        0 < gA ∧ 0 < gAe ∧ ∀ t : ℕ, p.A t = gA ^ t ∧ p.Ae t = gAe ^ t) ∧
      (∀ G p, data.IsDirectedTechnology G p ↔
        IsInputSavingTechnologyMenu G ∧ ∀ t : ℕ,
          G (p.A (t + 1) / p.A t) (p.Ae (t + 1) / p.Ae t) = 1) ∧
      (∀ G f fe n p, data.IsDirectedByResearch G f fe n p ↔
        data.IsDirectedTechnology G p ∧
        (∀ t : ℕ, n t ∈ Set.Icc 0 1 ∧
          p.A (t + 1) / p.A t = f (n t) ∧
          p.Ae (t + 1) / p.Ae t = fe (1 - n t))) ∧
      (∀ p t, data.energyIncomeShare p t =
        p.Ae t * p.e t *
          deriv (fun z => data.production (p.A t * p.k t ^ α) z) (p.Ae t * p.e t) /
            p.y t) ∧
      (∀ tech p, data.IsACGP tech p ↔
        data.IsOptimal tech p ∧
        (∀ z ∈ finiteEnergyGrowthVariables p, ∃ g : ℝ, HasAsymptoticGrowth z g) ∧
        ∃ gc : ℝ, HasAsymptoticGrowth p.c gc ∧ β * gc ^ (1 - σ) < 1) ∧
      (∀ tech p, data.IsEBGP tech p ↔
        data.IsACGP tech p ∧
        (∀ z ∈ finiteEnergyGrowthVariables p, ∃ gz : ℝ, HasExactGrowth z gz) ∧
        ∃ g s : ℝ, HasExactGrowth p.k g ∧ HasExactGrowth p.c g ∧
          HasExactGrowth p.y g ∧ β * g ^ (1 - σ) < 1 ∧ s ∈ Set.Ioo 0 1 ∧
          ∀ t : ℕ, data.energyIncomeShare p t = s) }

end WantedExt.Economics.CapitalResourceDirectedTechnicalChangeWanted
