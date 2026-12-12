/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-! # Agency and contract foundations

Principal–agent moral hazard, the first-order approach, moral hazard in teams and the
Hart–Moore property-rights model of the firm.
-/

@[expose] public section

namespace WantedExt.Economics.AgencyContractFoundationsWanted

/-! ## The principal–agent moral hazard model -/

/-- **Principal–agent moral hazard model.** Actions form an interval `A ⊆ ℝ` with cost `c`;
the contractible pair `z = (x, y)` has density `f a z` with respect to a fixed reference measure,
with support independent of `a ∈ A`; the agent has a strictly increasing, strictly concave
utility `u` over money and reservation utility `Ubar`; the risk-neutral principal receives
`value x - w`. Source: B. Holmström, *Moral Hazard and Observability*, Bell J. Econ. 10 (1979),
https://doi.org/10.2307/3003320. -/
structure MoralHazardModel (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  /-- The reference measure on outcome–signal pairs. -/
  refMeasure : MeasureTheory.Measure (X × Y)
  /-- The interval of actions. -/
  A : Set ℝ
  convex_A : Convex ℝ A
  /-- The cost of effort. -/
  c : ℝ → ℝ
  /-- The density `f a (x, y)`. -/
  f : ℝ → X × Y → ℝ
  f_nonneg : ∀ a z, 0 ≤ f a z
  integral_f : ∀ a ∈ A, MeasureTheory.integral refMeasure (f a) = 1
  support_eq : ∀ a ∈ A, ∀ a' ∈ A, ∀ z, 0 < f a z ↔ 0 < f a' z
  /-- The agent's utility over money. -/
  u : ℝ → ℝ
  u_strictMono : StrictMono u
  u_strictConcave : StrictConcaveOn ℝ Set.univ u
  /-- The reservation utility. -/
  Ubar : ℝ
  /-- The monetary value of the outcome `x` to the principal. -/
  value : X → ℝ

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Agent's expected utility.** `U(s, a) = ∫ u (s z) * f a z - c a`. Source: Holmström (1979),
https://doi.org/10.2307/3003320. -/
noncomputable def agentUtility (M : MoralHazardModel X Y) (s : X × Y → ℝ) (a : ℝ) : ℝ :=
  MeasureTheory.integral M.refMeasure (fun z => M.u (s z) * M.f a z) - M.c a

/-- **Principal's expected payoff.** `∫ (value x - s z) * f a z`. Source: Holmström (1979),
https://doi.org/10.2307/3003320. -/
noncomputable def principalPayoff (M : MoralHazardModel X Y) (s : X × Y → ℝ) (a : ℝ) : ℝ :=
  MeasureTheory.integral M.refMeasure (fun z => (M.value z.1 - s z) * M.f a z)

/-- **Contracts with a wage floor.** Wage schedules `s` with `floor ≤ s z` everywhere (no floor
when `floor = ⊥`) that are measurable and whose expected wage, utility and principal payoff are
integrable at every action.
Source: Holmström (1979), https://doi.org/10.2307/3003320. -/
def contracts (M : MoralHazardModel X Y) (floor : WithBot ℝ) : Set (X × Y → ℝ) :=
  {s | MeasureTheory.StronglyMeasurable s ∧ (∀ z, floor ≤ ((s z : ℝ) : WithBot ℝ)) ∧
    ∀ a ∈ M.A, MeasureTheory.Integrable (fun z => M.u (s z) * M.f a z) M.refMeasure ∧
      MeasureTheory.Integrable (fun z => s z * M.f a z) M.refMeasure ∧
      MeasureTheory.Integrable (fun z => (M.value z.1 - s z) * M.f a z) M.refMeasure}

/-- **Outcome-only contracts.** The contracts of `contracts M floor` that depend on `x` alone.
Source: Holmström (1979), https://doi.org/10.2307/3003320. -/
def outcomeContracts (M : MoralHazardModel X Y) (floor : WithBot ℝ) : Set (X × Y → ℝ) :=
  {s | s ∈ contracts M floor ∧ ∃ g : X → ℝ, ∀ z, s z = g z.1}

/-- **Incentive compatibility.** `a ∈ argmax_{a' ∈ A} U(s, a')`. Source: Holmström (1979),
https://doi.org/10.2307/3003320. -/
def IsIncentiveCompatible (M : MoralHazardModel X Y) (s : X × Y → ℝ) (a : ℝ) : Prop :=
  a ∈ M.A ∧ ∀ a' ∈ M.A, agentUtility M s a' ≤ agentUtility M s a

/-- **Individual rationality.** `Ubar ≤ U(s, a)`. Source: Holmström (1979),
https://doi.org/10.2307/3003320. -/
def IsIndividuallyRational (M : MoralHazardModel X Y) (s : X × Y → ℝ) (a : ℝ) : Prop :=
  M.Ubar ≤ agentUtility M s a

/-- **Optimal contract.** `(s, a)` solves the principal's problem over the class `C`: it is
incentive compatible and individually rational, and no such pair from `C` pays the principal
more. Source: Holmström (1979), https://doi.org/10.2307/3003320. -/
def IsOptimal (M : MoralHazardModel X Y) (C : Set (X × Y → ℝ)) (s : X × Y → ℝ) (a : ℝ) :
    Prop :=
  s ∈ C ∧ IsIncentiveCompatible M s a ∧ IsIndividuallyRational M s a ∧
    ∀ s' ∈ C, ∀ a', IsIncentiveCompatible M s' a' → IsIndividuallyRational M s' a' →
      principalPayoff M s' a' ≤ principalPayoff M s a

/-- **Relaxed problem.** Incentive compatibility is replaced by `a ∈ A` and the first-order
condition `∂ₐ U(s, a) = 0`. Source: W. P. Rogerson, Econometrica 53 (1985),
https://doi.org/10.2307/1913212. -/
def IsRelaxedOptimal (M : MoralHazardModel X Y) (C : Set (X × Y → ℝ)) (s : X × Y → ℝ)
    (a : ℝ) : Prop :=
  s ∈ C ∧ a ∈ M.A ∧ HasDerivAt (agentUtility M s) 0 a ∧ IsIndividuallyRational M s a ∧
    ∀ s' ∈ C, ∀ a' ∈ M.A, HasDerivAt (agentUtility M s') 0 a' →
      IsIndividuallyRational M s' a' → principalPayoff M s' a' ≤ principalPayoff M s a

/-- **Validity of the first-order approach** over `C`: every solution of the relaxed problem
solves the original problem. Source: Rogerson (1985), https://doi.org/10.2307/1913212. -/
def FirstOrderApproachValid (M : MoralHazardModel X Y) (C : Set (X × Y → ℝ)) : Prop :=
  ∀ s a, IsRelaxedOptimal M C s a → IsOptimal M C s a

/-- **Sufficient statistic.** `f a (x, y) = g x a * h (x, y)` with `g, h ≥ 0`, for all `(x, y)`
and `a ∈ A`. Source: Holmström (1979), https://doi.org/10.2307/3003320. -/
def IsSufficientStatistic (M : MoralHazardModel X Y) : Prop :=
  ∃ g : X → ℝ → ℝ, ∃ h : X × Y → ℝ, (∀ x a, 0 ≤ g x a) ∧ (∀ z, 0 ≤ h z) ∧
    ∀ z, ∀ a ∈ M.A, M.f a z = g z.1 a * h z

/-- **Informative signal.** `x` is not a sufficient statistic for `(x, y)` with respect to `a`.
Source: Holmström (1979), https://doi.org/10.2307/3003320. -/
def IsInformative (M : MoralHazardModel X Y) : Prop :=
  ¬ IsSufficientStatistic M

/-- **Likelihood ratio** `f_a (z | a) / f (z | a)`. Source: Holmström (1979),
https://doi.org/10.2307/3003320. -/
noncomputable def likelihoodRatio (M : MoralHazardModel X Y) (a : ℝ) (z : X × Y) : ℝ :=
  deriv (fun b => M.f b z) a / M.f a z

/-- **Informative at `a`.** The likelihood ratio at `a` is not almost everywhere a function of
`x` alone under the law `f a · refMeasure` of `(x, y)` at `a`. Source: Holmström (1979),
https://doi.org/10.2307/3003320. -/
def IsInformativeAt (M : MoralHazardModel X Y) (a : ℝ) : Prop :=
  ¬ ∃ φ : X → ℝ, ∀ᶠ z in MeasureTheory.ae M.refMeasure,
    0 < M.f a z → likelihoodRatio M a z = φ z.1

/-- **Pareto improvement.** The agent's best response `a'` to `s'` makes both parties weakly
better off than `(s, a)` and one of them strictly better off. Source: Holmström (1979),
https://doi.org/10.2307/3003320. -/
def IsParetoImprovement (M : MoralHazardModel X Y) (s' : X × Y → ℝ) (a' : ℝ)
    (s : X × Y → ℝ) (a : ℝ) : Prop :=
  IsIncentiveCompatible M s' a' ∧ agentUtility M s a ≤ agentUtility M s' a' ∧
    principalPayoff M s a ≤ principalPayoff M s' a' ∧
    (agentUtility M s a < agentUtility M s' a' ∨ principalPayoff M s a < principalPayoff M s' a')

/-- **Holmström's sufficient statistic principle.** Assume `f` is differentiable in `a`, `u` and
`c` are differentiable, `c' > 0` on `A`, and the first-order approach is valid for contracts on
`x` alone and on `(x, y)`. (1) An optimal contract `s` implementing `a*` in the interior of `A`
has `λ ≥ 0`, `μ > 0` with `1 / u'(s z) = λ + μ f_a(z | a*) / f(z | a*)` for almost every `z`
in the support at which the wage floor does not bind. (2) With no wage floor, if `s(x)` is
optimal among contracts on `x` alone and implements an interior `a*`, then informativeness of
`y` at `a*` gives a Pareto-improving contract `s'(x, y)`; conversely such a contract exists only
if `y` is informative about `a`. Source: B. Holmström, *Moral Hazard and Observability*, Bell J.
Econ. 10 (1979), 74–91, https://doi.org/10.2307/3003320. -/
public theorem_wanted holmstrom_sufficient_statistic (M : MoralHazardModel X Y)
    (floor : WithBot ℝ) :
    (∀ z, Differentiable ℝ (fun a => M.f a z)) → Differentiable ℝ M.u →
    Differentiable ℝ M.c → (∀ a ∈ M.A, 0 < deriv M.c a) →
    FirstOrderApproachValid M (outcomeContracts M floor) →
    FirstOrderApproachValid M (contracts M floor) →
    (∀ s a, a ∈ interior M.A → IsOptimal M (contracts M floor) s a →
      ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 < mu ∧ ∀ᶠ z in MeasureTheory.ae M.refMeasure,
        floor < ((s z : ℝ) : WithBot ℝ) → 0 < M.f a z →
          1 / deriv M.u (s z) = lam + mu * likelihoodRatio M a z) ∧
    (floor = ⊥ → ∀ s a, a ∈ interior M.A → IsOptimal M (outcomeContracts M floor) s a →
      (IsInformativeAt M a →
        ∃ s' ∈ contracts M floor, ∃ a', IsParetoImprovement M s' a' s a) ∧
      ((∃ s' ∈ contracts M floor, ∃ a', IsParetoImprovement M s' a' s a) → IsInformative M))

/-! ## Finitely many outcomes: the first-order approach -/

/-- **Finite-outcome agency model.** Outcomes `x₁ < ⋯ < xₘ` with probabilities `p j a > 0` on
the action interval `A`, twice differentiable in `a` and summing to `1`; agent utility
`Σ p j a * u (s j) - a` with `u` strictly increasing and strictly concave; risk-neutral
principal. Source: W. P. Rogerson, *The First-Order Approach to Principal-Agent Problems*,
Econometrica 53 (1985), https://doi.org/10.2307/1913212. -/
structure FiniteAgencyModel (m : ℕ) where
  /-- The outcomes. -/
  x : Fin m → ℝ
  x_strictMono : StrictMono x
  /-- The action interval. -/
  A : Set ℝ
  convex_A : Convex ℝ A
  /-- The outcome probabilities. -/
  p : Fin m → ℝ → ℝ
  p_pos : ∀ j, ∀ a ∈ A, 0 < p j a
  sum_p : ∀ a ∈ A, ∑ j, p j a = 1
  p_contDiff : ∀ j, ContDiff ℝ 2 (p j)
  /-- The agent's utility over wages. -/
  u : ℝ → ℝ
  u_strictMono : StrictMono u
  u_strictConcave : StrictConcaveOn ℝ Set.univ u
  /-- The reservation utility. -/
  Ubar : ℝ

namespace FiniteAgencyModel

variable {m : ℕ}

/-- **Agent's utility** `U(s, a) = Σ p j a * u (s j) - a`. Source: Rogerson (1985),
https://doi.org/10.2307/1913212. -/
noncomputable def utility (M : FiniteAgencyModel m) (s : Fin m → ℝ) (a : ℝ) : ℝ :=
  ∑ j, M.p j a * M.u (s j) - a

/-- **Principal's payoff** `Σ p j a * (x j - s j)`. Source: Rogerson (1985),
https://doi.org/10.2307/1913212. -/
noncomputable def payoff (M : FiniteAgencyModel m) (s : Fin m → ℝ) (a : ℝ) : ℝ :=
  ∑ j, M.p j a * (M.x j - s j)

/-- **Distribution function** `F j a = p 1 a + ⋯ + p j a`. Source: Rogerson (1985),
https://doi.org/10.2307/1913212. -/
noncomputable def cdf (M : FiniteAgencyModel m) (j : Fin m) (a : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => i ≤ j), M.p i a

/-- **MLRP.** `p j' a / p j a` is nondecreasing in `j` for every `a ∈ A`. Source: Rogerson
(1985), https://doi.org/10.2307/1913212. -/
def SatisfiesMLRP (M : FiniteAgencyModel m) : Prop :=
  ∀ a ∈ M.A, Monotone (fun j => deriv (M.p j) a / M.p j a)

/-- **CDFC.** Each `F j` is convex on `A`. Source: Rogerson (1985),
https://doi.org/10.2307/1913212. -/
def SatisfiesCDFC (M : FiniteAgencyModel m) : Prop :=
  ∀ j, ConvexOn ℝ M.A (M.cdf j)

/-- **Optimal contract.** `(s, a)` is incentive compatible, individually rational and maximizes
the principal's payoff among such pairs. Source: Rogerson (1985),
https://doi.org/10.2307/1913212. -/
def IsOptimal (M : FiniteAgencyModel m) (s : Fin m → ℝ) (a : ℝ) : Prop :=
  a ∈ M.A ∧ (∀ b ∈ M.A, M.utility s b ≤ M.utility s a) ∧ M.Ubar ≤ M.utility s a ∧
    ∀ s' a', a' ∈ M.A → (∀ b ∈ M.A, M.utility s' b ≤ M.utility s' a') →
      M.Ubar ≤ M.utility s' a' → M.payoff s' a' ≤ M.payoff s a

/-- **Agent's first-order (KKT) condition on `A`**: `a ∈ A` and `U(s, ·)` has a derivative `d`
at `a` with `d (b - a) ≤ 0` for all `b ∈ A` (so `d = 0` at interior actions, `d ≤ 0` at the
left endpoint and `d ≥ 0` at the right endpoint). Source: Rogerson (1985),
https://doi.org/10.2307/1913212. -/
def SatisfiesFOC (M : FiniteAgencyModel m) (s : Fin m → ℝ) (a : ℝ) : Prop :=
  a ∈ M.A ∧ ∃ d, HasDerivAt (M.utility s) d a ∧ ∀ b ∈ M.A, d * (b - a) ≤ 0

/-- **Relaxed optimum.** Incentive compatibility is replaced by the agent's first-order
condition on `A`. Source: Rogerson (1985), https://doi.org/10.2307/1913212. -/
def IsRelaxedOptimal (M : FiniteAgencyModel m) (s : Fin m → ℝ) (a : ℝ) : Prop :=
  M.SatisfiesFOC s a ∧ M.Ubar ≤ M.utility s a ∧
    ∀ s' a', M.SatisfiesFOC s' a' → M.Ubar ≤ M.utility s' a' →
      M.payoff s' a' ≤ M.payoff s a

end FiniteAgencyModel

/-- **Mirrlees–Rogerson first-order approach theorem.** Under MLRP and CDFC every solution of
the relaxed problem solves the principal–agent problem, and its wage schedule is nondecreasing
in the outcome. Sources: W. P. Rogerson, Econometrica 53 (1985), 1357–1367,
https://doi.org/10.2307/1913212; J. A. Mirrlees, Rev. Econ. Stud. 66 (1999), 3–21,
https://doi.org/10.1111/1467-937x.00075. -/
public theorem_wanted mirrlees_rogerson_first_order_approach (m : ℕ)
    (M : FiniteAgencyModel m) :
    M.SatisfiesMLRP → M.SatisfiesCDFC →
      ∀ s a, M.IsRelaxedOptimal s a → M.IsOptimal s a ∧ Monotone s

/-! ## Moral hazard in teams -/

/-- **Team model.** Agents `i : Fin n` choose efforts `aᵢ ≥ 0` at cost `vᵢ` (strictly
increasing, convex, differentiable, `vᵢ 0 = 0`); output is strictly increasing, concave and
differentiable on the nonnegative orthant with output `0` at `0`. Source: B. Holmström,
*Moral Hazard in Teams*, Bell J. Econ. 13 (1982), https://doi.org/10.2307/3003457. -/
structure TeamModel (n : ℕ) where
  /-- The effort costs. -/
  v : Fin n → ℝ → ℝ
  v_strictMono : ∀ i, StrictMonoOn (v i) (Set.Ici 0)
  v_convex : ∀ i, ConvexOn ℝ (Set.Ici 0) (v i)
  v_diff : ∀ i, Differentiable ℝ (v i)
  v_zero : ∀ i, v i 0 = 0
  /-- The output function. -/
  output : (Fin n → ℝ) → ℝ
  output_strictMono : StrictMonoOn output (Set.Ici 0)
  output_concave : ConcaveOn ℝ (Set.Ici 0) output
  output_diff : Differentiable ℝ output
  output_zero : output 0 = 0

namespace TeamModel

variable {n : ℕ}

/-- **Net surplus** `x(a) - Σ vᵢ(aᵢ)`. Source: Holmström (1982),
https://doi.org/10.2307/3003457. -/
noncomputable def surplus (T : TeamModel n) (a : Fin n → ℝ) : ℝ :=
  T.output a - ∑ i, T.v i (a i)

/-- **Efficient effort profile**: maximizes net surplus over `a ≥ 0`. Source: Holmström (1982),
https://doi.org/10.2307/3003457. -/
def IsEfficient (T : TeamModel n) (a : Fin n → ℝ) : Prop :=
  0 ≤ a ∧ ∀ b, 0 ≤ b → T.surplus b ≤ T.surplus a

/-- **Nash equilibrium** of the effort game under sharing rules `s`: no agent gains from any
effort `t ≥ 0`, agent `i` receiving `sᵢ(x(a)) - vᵢ(aᵢ)`. Source: Holmström (1982),
https://doi.org/10.2307/3003457. -/
def IsNash (T : TeamModel n) (s : Fin n → ℝ → ℝ) (a : Fin n → ℝ) : Prop :=
  0 ≤ a ∧ ∀ i, ∀ t : ℝ, 0 ≤ t →
    s i (T.output (Function.update a i t)) - T.v i t ≤ s i (T.output a) - T.v i (a i)

/-- **Budget-breaking sharing rule** `sᵢ(y) = bᵢ` if `y ≥ x(a*)` and `0` otherwise. Source:
Holmström (1982), https://doi.org/10.2307/3003457. -/
noncomputable def budgetBreakingRule (T : TeamModel n) (astar b : Fin n → ℝ) :
    Fin n → ℝ → ℝ :=
  fun i y => if T.output astar ≤ y then b i else 0

end TeamModel

/-- **Budget balance** `Σ sᵢ(y) = y` for every `y`. Source: Holmström (1982),
https://doi.org/10.2307/3003457. -/
def IsBudgetBalanced {n : ℕ} (s : Fin n → ℝ → ℝ) : Prop :=
  ∀ y, ∑ i, s i y = y

/-- **Holmström's moral hazard in teams theorem.** For `n ≥ 2` and an efficient profile `a*`
with all `a*ᵢ > 0`: (1) no budget-balanced profile of differentiable sharing rules makes `a*` a
Nash equilibrium; (2) numbers `bᵢ ≥ vᵢ(a*ᵢ)` with
`Σ bᵢ = x(a*)` exist, and for any such numbers the budget-breaking rule never pays out more
than an output `y ≥ 0` and makes `a*` a Nash equilibrium. Source:
B. Holmström, *Moral Hazard in Teams*, Bell J. Econ. 13 (1982), 324–340,
https://doi.org/10.2307/3003457. -/
public theorem_wanted holmstrom_moral_hazard_in_teams (n : ℕ) (T : TeamModel n)
    (astar : Fin n → ℝ) :
    2 ≤ n → T.IsEfficient astar → (∀ i, 0 < astar i) →
    (¬ ∃ s : Fin n → ℝ → ℝ, IsBudgetBalanced s ∧ (∀ i, Differentiable ℝ (s i)) ∧
      T.IsNash s astar) ∧
    (∃ b : Fin n → ℝ, (∀ i, T.v i (astar i) ≤ b i) ∧ ∑ i, b i = T.output astar) ∧
    ∀ b : Fin n → ℝ, (∀ i, T.v i (astar i) ≤ b i) → ∑ i, b i = T.output astar →
      (∀ y : ℝ, 0 ≤ y → ∑ i, T.budgetBreakingRule astar b i y ≤ y) ∧
      T.IsNash (T.budgetBreakingRule astar b) astar

/-! ## The Hart–Moore property-rights model -/

/-- **Hart–Moore coalitional model.** Agents `I` invest `xᵢ ∈ [0, x̄ᵢ]` at cost `Cᵢ` (twice
differentiable, increasing, strictly convex, `Cᵢ 0 = 0`); `V S A x ≥ 0` is the value coalition
`S` creates with assets `A`, `V ∅ A x = 0`, `V S A` twice differentiable and concave; the
marginal return `vⁱ(S, A | x) = ∂V/∂xᵢ` vanishes for `i ∉ S`, investments are complementary,
`V` is superadditive and marginal returns increase with the coalition and its assets. Source:
O. Hart and J. Moore, J. Polit. Econ. 98 (1990), https://doi.org/10.1086/261729. -/
structure HartMooreModel (I 𝒜 : Type*) [Fintype I] [DecidableEq I] [Fintype 𝒜]
    [DecidableEq 𝒜] where
  /-- The investment bounds. -/
  xbar : I → ℝ
  xbar_pos : ∀ i, 0 < xbar i
  /-- The investment costs. -/
  C : I → ℝ → ℝ
  C_contDiff : ∀ i, ContDiff ℝ 2 (C i)
  C_mono : ∀ i, MonotoneOn (C i) (Set.Icc 0 (xbar i))
  C_strictConvex : ∀ i, StrictConvexOn ℝ (Set.Icc 0 (xbar i)) (C i)
  C_zero : ∀ i, C i 0 = 0
  /-- The coalitional value function. -/
  V : Finset I → Finset 𝒜 → (I → ℝ) → ℝ
  V_contDiff : ∀ S A, ContDiff ℝ 2 (V S A)
  V_nonneg : ∀ S A x, (∀ i, x i ∈ Set.Icc 0 (xbar i)) → 0 ≤ V S A x
  V_empty : ∀ A x, V ∅ A x = 0
  V_concave : ∀ S A, ConcaveOn ℝ {x | ∀ i, x i ∈ Set.Icc 0 (xbar i)} (V S A)
  marginal_eq_zero : ∀ S A x i, i ∉ S →
    deriv (fun t => V S A (Function.update x i t)) (x i) = 0
  complementary : ∀ S A x i j, (∀ k, x k ∈ Set.Icc 0 (xbar k)) → j ≠ i →
    0 ≤ deriv (fun s => deriv (fun t => V S A (Function.update (Function.update x j s) i t))
      (Function.update x j s i)) (x j)
  superadditive : ∀ S S' A A' x, (∀ k, x k ∈ Set.Icc 0 (xbar k)) → S' ⊆ S → A' ⊆ A →
    V S' A' x + V (S \ S') (A \ A') x ≤ V S A x
  marginal_mono : ∀ S S' A A' x i, (∀ k, x k ∈ Set.Icc 0 (xbar k)) → S' ⊆ S → A' ⊆ A →
    deriv (fun t => V S' A' (Function.update x i t)) (x i) ≤
      deriv (fun t => V S A (Function.update x i t)) (x i)

namespace HartMooreModel

variable {I 𝒜 : Type*} [Fintype I] [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜]

/-- **Investment box** `Π [0, x̄ᵢ]`. Source: Hart–Moore (1990), https://doi.org/10.1086/261729. -/
def investmentBox (M : HartMooreModel I 𝒜) : Set (I → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc 0 (M.xbar i)}

/-- **Marginal return** `vⁱ(S, A | x) = ∂V(S, A | x)/∂xᵢ`. Source: Hart–Moore (1990),
https://doi.org/10.1086/261729. -/
noncomputable def marginalReturn (M : HartMooreModel I 𝒜) (S : Finset I) (A : Finset 𝒜)
    (x : I → ℝ) (i : I) : ℝ :=
  deriv (fun t => M.V S A (Function.update x i t)) (x i)

/-- **Ownership allocation**: pairwise disjoint asset sets covering all assets. Source:
Hart–Moore (1990), https://doi.org/10.1086/261729. -/
def IsOwnership (α : I → Finset 𝒜) : Prop :=
  (∀ i j, i ≠ j → Disjoint (α i) (α j)) ∧ ∀ a, ∃ i, a ∈ α i

/-- **Shapley weight** `p(S) = (|S| - 1)! (n - |S|)! / n!`. Source: Hart–Moore (1990),
https://doi.org/10.1086/261729. -/
noncomputable def shapleyWeight (S : Finset I) : ℝ :=
  (((S.card - 1).factorial * (Fintype.card I - S.card).factorial : ℕ) : ℝ) /
    ((Fintype.card I).factorial : ℝ)

/-- **Bargaining payoff (Shapley value)** `Bᵢ(α | x) = Σ_{S ∋ i} p(S) [V(S, α(S) | x) -
V(S \ {i}, α(S \ {i}) | x)]`, where `α(S) = ⋃_{j ∈ S} α j`. Source: Hart–Moore (1990),
https://doi.org/10.1086/261729. -/
noncomputable def bargainingPayoff (M : HartMooreModel I 𝒜) (α : I → Finset 𝒜) (x : I → ℝ)
    (i : I) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset I => i ∈ S), shapleyWeight S *
    (M.V S (S.biUnion α) x - M.V (S.erase i) ((S.erase i).biUnion α) x)

/-- **Investment equilibrium**: `x` is a Nash equilibrium of the game in which agent `i`
chooses `xᵢ ∈ [0, x̄ᵢ]` to maximize `Bᵢ(α | x) - Cᵢ(xᵢ)`. Source: Hart–Moore (1990),
https://doi.org/10.1086/261729. -/
def IsInvestmentEquilibrium (M : HartMooreModel I 𝒜) (α : I → Finset 𝒜) (x : I → ℝ) :
    Prop :=
  x ∈ M.investmentBox ∧ ∀ i, ∀ t ∈ Set.Icc 0 (M.xbar i),
    M.bargainingPayoff α (Function.update x i t) i - M.C i t ≤
      M.bargainingPayoff α x i - M.C i (x i)

/-- **Total surplus** `V(I, 𝒜 | x) - Σ Cᵢ(xᵢ)`. Source: Hart–Moore (1990),
https://doi.org/10.1086/261729. -/
noncomputable def totalSurplus (M : HartMooreModel I 𝒜) (x : I → ℝ) : ℝ :=
  M.V Finset.univ Finset.univ x - ∑ i, M.C i (x i)

/-- **First best**: maximizes total surplus over the investment box. Source: Hart–Moore
(1990), https://doi.org/10.1086/261729. -/
def IsFirstBest (M : HartMooreModel I 𝒜) (x : I → ℝ) : Prop :=
  x ∈ M.investmentBox ∧ ∀ y ∈ M.investmentBox, M.totalSurplus y ≤ M.totalSurplus x

/-- **Optimal ownership**: total surplus at the equilibrium investments is maximal among all
ownership allocations. Source: Hart–Moore (1990), https://doi.org/10.1086/261729. -/
def IsOptimalOwnership (M : HartMooreModel I 𝒜) (α : I → Finset 𝒜) : Prop :=
  IsOwnership α ∧ ∀ x, M.IsInvestmentEquilibrium α x → ∀ α', IsOwnership α' →
    ∀ x', M.IsInvestmentEquilibrium α' x' → M.totalSurplus x' ≤ M.totalSurplus x

/-- **Marginal private return** `∂Bᵢ(α | x)/∂xᵢ`, agent `i`'s investment incentive. Source:
Hart–Moore (1990), https://doi.org/10.1086/261729. -/
noncomputable def marginalPrivateReturn (M : HartMooreModel I 𝒜) (α : I → Finset 𝒜)
    (x : I → ℝ) (i : I) : ℝ :=
  deriv (fun t => M.bargainingPayoff α (Function.update x i t) i) (x i)

/-- **Definition 1 (independent assets).** Access to either asset makes the other irrelevant
to every marginal return. Source: Hart–Moore (1990), https://doi.org/10.1086/261729. -/
def IndependentAssets (M : HartMooreModel I 𝒜) (am an : 𝒜) : Prop :=
  am ≠ an ∧ ∀ S (A : Finset 𝒜) x, x ∈ M.investmentBox → am ∈ A → an ∈ A → ∀ j ∈ S,
    M.marginalReturn S A x j = M.marginalReturn S (Finset.erase A am) x j ∧
      M.marginalReturn S A x j = M.marginalReturn S (Finset.erase A an) x j

/-- **Definition 2 (strictly complementary assets).** Each asset is unproductive without the
other. Source: Hart–Moore (1990), https://doi.org/10.1086/261729. -/
def StrictlyComplementaryAssets (M : HartMooreModel I 𝒜) (am an : 𝒜) : Prop :=
  am ≠ an ∧ ∀ S A x, x ∈ M.investmentBox → am ∈ A → an ∈ A → ∀ j ∈ S,
    M.marginalReturn S (Finset.erase A am) x j =
        M.marginalReturn S (Finset.erase (Finset.erase A am) an) x j ∧
      M.marginalReturn S (Finset.erase A an) x j =
        M.marginalReturn S (Finset.erase (Finset.erase A am) an) x j

/-- **Definition 3 (indispensable agent).** In coalitions without `i`, the asset `a` affects no
marginal return. Source: Hart–Moore (1990), https://doi.org/10.1086/261729. -/
def IsIndispensable (M : HartMooreModel I 𝒜) (i : I) (a : 𝒜) : Prop :=
  ∀ S A x, x ∈ M.investmentBox → i ∉ S → a ∈ A → ∀ j ∈ S,
    M.marginalReturn S A x j = M.marginalReturn S (Finset.erase A a) x j

/-- **Definition 4 (essential agent).** In coalitions without `i`, no asset affects any
marginal return. Source: Hart–Moore (1990), https://doi.org/10.1086/261729. -/
def IsEssential (M : HartMooreModel I 𝒜) (i : I) : Prop :=
  ∀ S A x, x ∈ M.investmentBox → i ∉ S → ∀ j ∈ S,
    M.marginalReturn S A x j = M.marginalReturn S ∅ x j

end HartMooreModel

open HartMooreModel in
/-- **Grossman–Hart–Moore property rights theory.** Assume each ownership allocation has a
unique investment equilibrium. (1) Every agent invests no more than at the first best. (2)
Moving assets `T` from agent `j` to agent `i` weakly raises `i`'s marginal private return and
weakly lowers `j`'s, at every investment profile. (3) Independent assets (with at least two
agents) are separately owned, and strictly complementary assets are jointly owned, under some
optimal allocation. (4) An agent indispensable to an asset owns it, and an essential agent owns
all assets, under some optimal allocation. Sources: S. J. Grossman and O. D. Hart, J. Polit.
Econ. 94 (1986), 691–719, https://doi.org/10.1086/261404; O. Hart and J. Moore, J. Polit. Econ.
98 (1990), 1119–1158, https://doi.org/10.1086/261729. -/
public theorem_wanted grossman_hart_moore_property_rights {I 𝒜 : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I] [Fintype 𝒜] [DecidableEq 𝒜] (M : HartMooreModel I 𝒜) :
    (∀ α, IsOwnership α → ∃! x, M.IsInvestmentEquilibrium α x) →
    (∀ α x xFB, IsOwnership α → M.IsInvestmentEquilibrium α x → M.IsFirstBest xFB →
      ∀ i, x i ≤ xFB i) ∧
    (∀ (α α' : I → Finset 𝒜) (i j : I) (T : Finset 𝒜), IsOwnership α → i ≠ j → T ⊆ α j →
      α' i = α i ∪ T → α' j = α j \ T → (∀ k, k ≠ i → k ≠ j → α' k = α k) →
      ∀ x ∈ M.investmentBox, M.marginalPrivateReturn α x i ≤ M.marginalPrivateReturn α' x i ∧
        M.marginalPrivateReturn α' x j ≤ M.marginalPrivateReturn α x j) ∧
    (∀ am an, M.IndependentAssets am an → 2 ≤ Fintype.card I →
      ∃ α, M.IsOptimalOwnership α ∧ ∃ i j, i ≠ j ∧ am ∈ α i ∧ an ∈ α j) ∧
    (∀ am an, M.StrictlyComplementaryAssets am an →
      ∃ α, M.IsOptimalOwnership α ∧ ∃ i, am ∈ α i ∧ an ∈ α i) ∧
    (∀ i a, M.IsIndispensable i a → ∃ α, M.IsOptimalOwnership α ∧ a ∈ α i) ∧
    (∀ i, M.IsEssential i → ∃ α, M.IsOptimalOwnership α ∧ α i = Finset.univ)

end WantedExt.Economics.AgencyContractFoundationsWanted
