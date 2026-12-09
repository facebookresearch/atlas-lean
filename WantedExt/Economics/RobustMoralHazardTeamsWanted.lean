/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Defs
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import MathlibExt.GameTheory.MixedNashExistence

@[expose] public section

/-!
# Robust moral hazard in teams

Dai and Toikka's robust team-incentives model: team output values, technologies,
contracts, and the surplus and profit guarantees (Section 2 setup, context for the
primary definition below), with the primary definition of contracts aligning the agents'
interests (Definition 3.1).

## References

* T. Dai and J. Toikka, *Robust incentives for teams*, Econometrica 90(4) (2022),
  1583–1613, https://doi.org/10.3982/ecta16280, Section 2 and Definition 3.1.
-/

namespace WantedExt.Economics.RobustMoralHazardTeamsWanted

/-- Team output values over finitely many outputs: each output `y` has value `value y`,
with a worst output `worst` whose value is the minimum `0`, and positive maximum value. -/
structure TeamOutputs (Y : Type*) [Fintype Y] where
  /-- The principal's value of each output. -/
  value : Y → ℝ
  /-- A worst output. -/
  worst : Y
  /-- The worst output attains the minimum value. -/
  worst_min : ∀ y, value worst ≤ value y
  /-- The minimum value is `0`. -/
  worst_zero : value worst = 0
  /-- The maximum value is positive (over the finite outputs, the supremum is attained). -/
  max_pos : 0 < sSup (Set.range value)

/-- A team contract: payment `pay y i` to each agent `i` at each output `y`, nonnegative
(limited liability). -/
structure TeamContract (I Y : Type*) where
  /-- Payment to agent `i` when output `y` realizes. -/
  pay : Y → I → ℝ
  /-- Limited liability: payments are nonnegative. -/
  pay_nonneg : ∀ y i, 0 ≤ pay y i

/-- A contract is budget balanced when payments exhaust the output value at every output. -/
def BudgetBalanced {I Y : Type*} [Fintype I] [Nonempty I] [Fintype Y] (out : TeamOutputs Y)
    (w : TeamContract I Y) : Prop :=
  ∀ y, ∑ i, w.pay y i = out.value y

/-- Expected payment to agent `i` under output distribution `F`:
`∑ y, F.weights y * w.pay y i`. -/
def expectedPay {I Y : Type*} [Nonempty I] [Fintype Y] (w : TeamContract I Y) (i : I)
    (F : Convexity.StdSimplex ℝ Y) : ℝ :=
  ∑ y, F.weights y * w.pay y i

/-- A team technology: finite action sets, nonnegative effort costs depending only on each
agent's own action, and an output distribution for each action profile. -/
structure TeamTechnology (I Y : Type*) [Fintype Y] (acts : I → Type*)
    [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)] where
  /-- Effort cost of agent `i`'s own action. -/
  cost : ∀ i, acts i → ℝ
  /-- Costs are nonnegative. -/
  cost_nonneg : ∀ i a, 0 ≤ cost i a
  /-- Output distribution at each action profile. -/
  dist : (∀ i, acts i) → Convexity.StdSimplex ℝ Y

/-- The known technology: a technology with a zero-cost action for each agent. -/
structure KnownTechnology (I Y : Type*) [Fintype Y] (acts0 : I → Type*)
    [∀ i, Fintype (acts0 i)] [∀ i, Nonempty (acts0 i)] extends
    TeamTechnology I Y acts0 where
  /-- A zero-cost action for each agent. -/
  zero_acts : ∀ i, acts0 i
  /-- The distinguished actions cost nothing. -/
  zero_cost : ∀ i, toTeamTechnology.cost i (zero_acts i) = 0

/-- Agent `i`'s payoff at action profile `a`: expected payment minus own effort cost. -/
def agentPayoff {I Y : Type*} [Nonempty I] [Fintype Y] {acts : I → Type*}
    [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)] (w : TeamContract I Y)
    (tech : TeamTechnology I Y acts) (i : I) (a : ∀ i, acts i) : ℝ :=
  expectedPay w i (tech.dist a) - tech.cost i (a i)

/-- The principal's payoff at output `y`: value minus total payments. -/
def principalPayoff {I Y : Type*} [Fintype I] [Nonempty I] [Fintype Y] (out : TeamOutputs Y)
    (w : TeamContract I Y) (y : Y) : ℝ :=
  out.value y - ∑ i, w.pay y i

/-- The game induced by a contract under a technology: every agent's payoff at every
action profile. -/
def inducedPayoffs {I Y : Type*} [Nonempty I] [Fintype Y] {acts : I → Type*}
    [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)] (w : TeamContract I Y)
    (tech : TeamTechnology I Y acts) : I → (∀ i, acts i) → ℝ :=
  fun i a => agentPayoff w tech i a

/-- The mixed profiles `σ`, one point of `StdSimplex ℝ (acts i)` per agent, such that for
every agent `i` and every mixed strategy `τ`, agent `i`'s expected payoff (expected payment
minus own cost) under `Function.update σ i τ` is at most that under `σ`
(`IsMixedNash (inducedPayoffs w tech) σ`): every agent's expected payoff weakly exceeds its
payoff after every unilateral mixed-strategy deviation. -/
def nashEquilibria {I Y : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Y]
    {acts : I → Type*} [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)]
    (w : TeamContract I Y) (tech : TeamTechnology I Y acts) :
    Set (∀ i, Convexity.StdSimplex ℝ (acts i)) :=
  {σ | MathlibExt.GameTheory.MixedNashExistence.IsMixedNash (inducedPayoffs w tech) σ}

/-- Probability of pure profile `a` when agents mix independently. -/
def profileProb {I : Type*} [Fintype I] [Nonempty I] {acts : I → Type*}
    (σ : ∀ i, Convexity.StdSimplex ℝ (acts i)) (a : ∀ i, acts i) : ℝ :=
  ∏ i, (σ i).weights (a i)

/-- The output distribution induced by mixed profile `σ`, mixing over action profiles:
`mixtureWeights tech σ y = ∑ a, (∏ i, (σ i).weights (a i)) * (tech.dist a).weights y`,
the weight of output `y` when agents mix independently. -/
def mixtureWeights {I Y : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Y]
    {acts : I → Type*} [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)]
    (tech : TeamTechnology I Y acts) (σ : ∀ i, Convexity.StdSimplex ℝ (acts i))
    (y : Y) : ℝ :=
  ∑ a, profileProb σ a * (tech.dist a).weights y

/-- Total surplus at mixed profile `σ`: expected value minus expected total effort cost. -/
def surplusObjective {I Y : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Y]
    {acts : I → Type*} [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)]
    (out : TeamOutputs Y) (tech : TeamTechnology I Y acts)
    (σ : ∀ i, Convexity.StdSimplex ℝ (acts i)) : ℝ :=
  ∑ y, mixtureWeights tech σ y * (out.value y - ∑ a, profileProb σ a * ∑ i, tech.cost i (a i))

/-- Principal's profit at mixed profile `σ`: expected value minus expected total payments. -/
def profitObjective {I Y : Type*} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Y]
    {acts : I → Type*} [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)]
    (out : TeamOutputs Y) (w : TeamContract I Y) (tech : TeamTechnology I Y acts)
    (σ : ∀ i, Convexity.StdSimplex ℝ (acts i)) : ℝ :=
  ∑ y, mixtureWeights tech σ y * principalPayoff out w y

/-- Maximal equilibrium surplus: supremum of surplus over mixed Nash equilibria. -/
noncomputable def surplusValue {I Y : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype Y] {acts : I → Type*} [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)]
    (out : TeamOutputs Y) (w : TeamContract I Y) (tech : TeamTechnology I Y acts) : ℝ :=
  sSup (surplusObjective out tech '' nashEquilibria w tech)

/-- Maximal equilibrium profit: supremum of profit over mixed Nash equilibria. -/
noncomputable def profitValue {I Y : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype Y] {acts : I → Type*} [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)]
    (out : TeamOutputs Y) (w : TeamContract I Y) (tech : TeamTechnology I Y acts) : ℝ :=
  sSup (profitObjective out w tech '' nashEquilibria w tech)

/-- A possible technology extending the known one: larger action sets with agreement on
known actions. -/
structure TechnologyExtension (I Y : Type*) [Fintype Y] {acts0 : I → Type*}
    [∀ i, Fintype (acts0 i)] [∀ i, Nonempty (acts0 i)]
    (known : KnownTechnology I Y acts0) (acts : I → Type*)
    [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)] extends
    TeamTechnology I Y acts where
  /-- Embedding of known actions into the larger action sets. -/
  emb : ∀ i, acts0 i → acts i
  /-- Embeddings are injective. -/
  emb_injective : ∀ i, Function.Injective (emb i)
  /-- Costs agree with the known technology on known actions. -/
  cost_agree : ∀ i, ∀ a0 : acts0 i,
    toTeamTechnology.cost i (emb i a0) = known.toTeamTechnology.cost i a0
  /-- Output distributions agree with the known technology on known profiles. -/
  dist_agree : ∀ a0 : ∀ i, acts0 i,
    toTeamTechnology.dist (fun i => emb i (a0 i)) = known.toTeamTechnology.dist a0

/-- Surplus guarantee: the infimum, over all finite technology extensions of the known
technology, of the supremum of surplus (`surplusValue`) over that extension's mixed Nash
equilibria. -/
noncomputable def surplusGuarantee {I Y : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype Y] {acts0 : I → Type*} [∀ i, Fintype (acts0 i)] [∀ i, Nonempty (acts0 i)]
    (out : TeamOutputs Y) (w : TeamContract I Y)
    (known : KnownTechnology I Y acts0) : ℝ :=
  sInf {s : ℝ | ∃ (acts : I → Type*) (fin : ∀ i, Fintype (acts i))
    (ne : ∀ i, Nonempty (acts i))
    (ext : @TechnologyExtension I Y inferInstance acts0 inferInstance inferInstance known
      acts fin ne),
    letI := fin; letI := ne; s = surplusValue out w ext.toTeamTechnology}

/-- Profit guarantee: the infimum, over all finite technology extensions of the known
technology, of the supremum of profit (`profitValue`) over that extension's mixed Nash
equilibria. -/
noncomputable def profitGuarantee {I Y : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype Y] {acts0 : I → Type*} [∀ i, Fintype (acts0 i)] [∀ i, Nonempty (acts0 i)]
    (out : TeamOutputs Y) (w : TeamContract I Y)
    (known : KnownTechnology I Y acts0) : ℝ :=
  sInf {s : ℝ | ∃ (acts : I → Type*) (fin : ∀ i, Fintype (acts i))
    (ne : ∀ i, Nonempty (acts i))
    (ext : @TechnologyExtension I Y inferInstance acts0 inferInstance inferInstance known
      acts fin ne),
    letI := fin; letI := ne; s = profitValue out w ext.toTeamTechnology}

/-- A contract aligns the agents' interests when, whenever some agent strictly prefers an output
distribution `F` to an output distribution `G`, every agent weakly prefers `F`
to `G` (T. Dai and J. Toikka, *Robust incentives for teams*, Econometrica 90(4) (2022),
Definition 3.1, https://doi.org/10.3982/ecta16280). The outputs `out` ground `Y` as the
model's finite output set. -/
def_wanted AlignsAgentsInterests (I Y : Type*) [Fintype I] [Nonempty I] [Fintype Y]
    (out : TeamOutputs Y) :
    { P : TeamContract I Y → Prop //
      ∀ w, P w ↔ ∀ (i j : I) (F G : Convexity.StdSimplex ℝ Y),
        expectedPay w i F > expectedPay w i G → expectedPay w j F ≥ expectedPay w j G }

end WantedExt.Economics.RobustMoralHazardTeamsWanted
