/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Defs
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import MathlibExt.GameTheory.MixedNashExistence
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

@[expose] public section

/-!
# Robust moral hazard in teams

Dai and Toikka's robust team-incentives model: team output values, technologies,
contracts, and the surplus and profit guarantees (Section 2 setup, context for the
primary definition below), with the primary definition of contracts aligning the agents'
interests (Definition 3.1).

`robustMoralHazardInTeams` states the model at once: the two guarantees of a contract, budget
balance and interest alignment, and, for every technology, that the mixed Nash equilibria form a
nonempty compact set on which the surplus and the profit, continuous in the profile, attain
their suprema.

## Implementation notes

* The declarations keep the full names they had as wanted statements in
  `WantedExt/Economics/RobustMoralHazardTeamsWanted.lean`, which this module replaces;
  `AlignsAgentsInterests` is now defined.
* No declaration here uses the nonemptiness of the set of agents, so `[Nonempty I]` is dropped,
  except from `AlignsAgentsInterests`, which keeps its statement.
* The guarantees take the infimum over the technologies whose action sets lie in the universe
  of the known technology's, so that they carry no universe parameter of their own.
* `StdSimplex` carries Mathlib's topology, in which a simplex over a finite set is compact. The
  set of equilibria is closed, being cut out by the weak inequalities of `IsMixedNash` between
  functions continuous in the profile, hence compact, and it is nonempty by
  `exists_isMixedNash`.

## References

* T. Dai and J. Toikka, *Robust incentives for teams*, Econometrica 90(4) (2022),
  1583–1613, https://doi.org/10.3982/ecta16280, Section 2 and Definition 3.1.
-/

namespace WantedExt.Economics.RobustMoralHazardTeamsWanted

universe u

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
def BudgetBalanced {I Y : Type*} [Fintype I] [Fintype Y] (out : TeamOutputs Y)
    (w : TeamContract I Y) : Prop :=
  ∀ y, ∑ i, w.pay y i = out.value y

/-- Expected payment to agent `i` under output distribution `F`:
`∑ y, F.weights y * w.pay y i`. -/
def expectedPay {I Y : Type*} [Fintype Y] (w : TeamContract I Y) (i : I)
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

-- The field keeps the name it had in the wanted module.
attribute [nolint defsWithUnderscore] KnownTechnology.zero_acts

/-- Agent `i`'s payoff at action profile `a`: expected payment minus own effort cost. -/
def agentPayoff {I Y : Type*} [Fintype Y] {acts : I → Type*}
    [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)] (w : TeamContract I Y)
    (tech : TeamTechnology I Y acts) (i : I) (a : ∀ i, acts i) : ℝ :=
  expectedPay w i (tech.dist a) - tech.cost i (a i)

/-- The principal's payoff at output `y`: value minus total payments. -/
def principalPayoff {I Y : Type*} [Fintype I] [Fintype Y] (out : TeamOutputs Y)
    (w : TeamContract I Y) (y : Y) : ℝ :=
  out.value y - ∑ i, w.pay y i

/-- The game induced by a contract under a technology: every agent's payoff at every
action profile. -/
def inducedPayoffs {I Y : Type*} [Fintype Y] {acts : I → Type*}
    [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)] (w : TeamContract I Y)
    (tech : TeamTechnology I Y acts) : I → (∀ i, acts i) → ℝ :=
  fun i a => agentPayoff w tech i a

/-- The mixed profiles `σ`, one point of `StdSimplex ℝ (acts i)` per agent, such that for
every agent `i` and every mixed strategy `τ`, agent `i`'s expected payoff (expected payment
minus own cost) under `Function.update σ i τ` is at most that under `σ`
(`IsMixedNash (inducedPayoffs w tech) σ`): every agent's expected payoff weakly exceeds its
payoff after every unilateral mixed-strategy deviation. -/
def nashEquilibria {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y]
    {acts : I → Type*} [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)]
    (w : TeamContract I Y) (tech : TeamTechnology I Y acts) :
    Set (∀ i, Convexity.StdSimplex ℝ (acts i)) :=
  {σ | MathlibExt.GameTheory.MixedNashExistence.IsMixedNash (inducedPayoffs w tech) σ}

/-- Probability of pure profile `a` when agents mix independently. -/
def profileProb {I : Type*} [Fintype I] {acts : I → Type*}
    (σ : ∀ i, Convexity.StdSimplex ℝ (acts i)) (a : ∀ i, acts i) : ℝ :=
  ∏ i, (σ i).weights (a i)

/-- The output distribution induced by mixed profile `σ`, mixing over action profiles:
`mixtureWeights tech σ y = ∑ a, (∏ i, (σ i).weights (a i)) * (tech.dist a).weights y`,
the weight of output `y` when agents mix independently. -/
def mixtureWeights {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y]
    {acts : I → Type*} [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)]
    (tech : TeamTechnology I Y acts) (σ : ∀ i, Convexity.StdSimplex ℝ (acts i))
    (y : Y) : ℝ :=
  ∑ a, profileProb σ a * (tech.dist a).weights y

/-- Total surplus at mixed profile `σ`: expected value minus expected total effort cost. -/
def surplusObjective {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y]
    {acts : I → Type*} [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)]
    (out : TeamOutputs Y) (tech : TeamTechnology I Y acts)
    (σ : ∀ i, Convexity.StdSimplex ℝ (acts i)) : ℝ :=
  ∑ y, mixtureWeights tech σ y * (out.value y - ∑ a, profileProb σ a * ∑ i, tech.cost i (a i))

/-- Principal's profit at mixed profile `σ`: expected value minus expected total payments. -/
def profitObjective {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y]
    {acts : I → Type*} [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)]
    (out : TeamOutputs Y) (w : TeamContract I Y) (tech : TeamTechnology I Y acts)
    (σ : ∀ i, Convexity.StdSimplex ℝ (acts i)) : ℝ :=
  ∑ y, mixtureWeights tech σ y * principalPayoff out w y

/-- Maximal equilibrium surplus: supremum of surplus over mixed Nash equilibria. -/
noncomputable def surplusValue {I Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype Y] {acts : I → Type*} [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)]
    (out : TeamOutputs Y) (w : TeamContract I Y) (tech : TeamTechnology I Y acts) : ℝ :=
  sSup (surplusObjective out tech '' nashEquilibria w tech)

/-- Maximal equilibrium profit: supremum of profit over mixed Nash equilibria. -/
noncomputable def profitValue {I Y : Type*} [Fintype I] [DecidableEq I]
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
noncomputable def surplusGuarantee {I Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype Y] {acts0 : I → Type u} [∀ i, Fintype (acts0 i)] [∀ i, Nonempty (acts0 i)]
    (out : TeamOutputs Y) (w : TeamContract I Y)
    (known : KnownTechnology I Y acts0) : ℝ :=
  sInf {s : ℝ | ∃ (acts : I → Type u) (fin : ∀ i, Fintype (acts i))
    (ne : ∀ i, Nonempty (acts i))
    (ext : @TechnologyExtension I Y inferInstance acts0 inferInstance inferInstance known
      acts fin ne),
    letI := fin; letI := ne; s = surplusValue out w ext.toTeamTechnology}

/-- Profit guarantee: the infimum, over all finite technology extensions of the known
technology, of the supremum of profit (`profitValue`) over that extension's mixed Nash
equilibria. -/
noncomputable def profitGuarantee {I Y : Type*} [Fintype I] [DecidableEq I]
    [Fintype Y] {acts0 : I → Type u} [∀ i, Fintype (acts0 i)] [∀ i, Nonempty (acts0 i)]
    (out : TeamOutputs Y) (w : TeamContract I Y)
    (known : KnownTechnology I Y acts0) : ℝ :=
  sInf {s : ℝ | ∃ (acts : I → Type u) (fin : ∀ i, Fintype (acts i))
    (ne : ∀ i, Nonempty (acts i))
    (ext : @TechnologyExtension I Y inferInstance acts0 inferInstance inferInstance known
      acts fin ne),
    letI := fin; letI := ne; s = profitValue out w ext.toTeamTechnology}

/-- A contract aligns the agents' interests when, whenever some agent strictly prefers an output
distribution `F` to an output distribution `G`, every agent weakly prefers `F`
to `G` (T. Dai and J. Toikka, *Robust incentives for teams*, Econometrica 90(4) (2022),
Definition 3.1, https://doi.org/10.3982/ecta16280). The outputs `_out` ground `Y` as the
model's finite output set. The predicate does not use `_out`, the finiteness of `I` or its
nonemptiness, which the statement keeps from the wanted declaration. -/
def AlignsAgentsInterests (I Y : Type*) [_hIfin : Fintype I] [_hIne : Nonempty I] [Fintype Y]
    (_out : TeamOutputs Y) :
    { P : TeamContract I Y → Prop //
      ∀ w, P w ↔ ∀ (i j : I) (F G : Convexity.StdSimplex ℝ Y),
        expectedPay w i F > expectedPay w i G → expectedPay w j F ≥ expectedPay w j G } :=
  ⟨fun w => ∀ (i j : I) (F G : Convexity.StdSimplex ℝ Y),
      expectedPay w i F > expectedPay w i G → expectedPay w j F ≥ expectedPay w j G,
    fun _ => Iff.rfl⟩

section Existence

open Convexity MathlibExt.GameTheory.MixedNashExistence

variable {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y] {acts : I → Type*}
  [∀ i, Fintype (acts i)]

omit [DecidableEq I] [∀ i, Fintype (acts i)] in
-- The probability of a pure profile is continuous in the mixed profile.
theorem continuous_profileProb (a : ∀ i, acts i) :
    Continuous fun σ : ∀ i, StdSimplex ℝ (acts i) => profileProb σ a := by
  unfold profileProb
  exact continuous_finsetProd _ fun i _ =>
    (StdSimplex.continuous_weights_apply ℝ (a i)).comp (continuous_apply i)

-- Expected payoffs are continuous in the mixed profile.
theorem continuous_expectedPayoff (u : I → (∀ i, acts i) → ℝ) (i : I) :
    Continuous fun σ : ∀ i, StdSimplex ℝ (acts i) => expectedPayoff u σ i := by
  unfold expectedPayoff
  exact continuous_finsetSum _ fun a _ => (continuous_profileProb a).mul continuous_const

variable [∀ i, Nonempty (acts i)]

-- The equilibria of a contract under a technology form a closed set of mixed profiles.
theorem isClosed_nashEquilibria (w : TeamContract I Y) (tech : TeamTechnology I Y acts) :
    IsClosed (nashEquilibria w tech) := by
  have h : nashEquilibria w tech = ⋂ i, ⋂ τ : StdSimplex ℝ (acts i),
      {σ | expectedPayoff (inducedPayoffs w tech) (Function.update σ i τ) i ≤
        expectedPayoff (inducedPayoffs w tech) σ i} := by
    ext σ
    simp [nashEquilibria, IsMixedNash]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun τ =>
    isClosed_le ((continuous_expectedPayoff _ i).comp (continuous_id.update i continuous_const))
      (continuous_expectedPayoff _ i)

-- Nash's theorem for the induced game: the equilibria form a nonempty set.
theorem nashEquilibria_nonempty (w : TeamContract I Y) (tech : TeamTechnology I Y acts) :
    (nashEquilibria w tech).Nonempty :=
  exists_isMixedNash (inducedPayoffs w tech)

-- The output distribution induced by a mixed profile is continuous in the profile.
theorem continuous_mixtureWeights (tech : TeamTechnology I Y acts) (y : Y) :
    Continuous fun σ : ∀ i, StdSimplex ℝ (acts i) => mixtureWeights tech σ y := by
  unfold mixtureWeights
  exact continuous_finsetSum _ fun a _ => (continuous_profileProb a).mul continuous_const

-- The surplus is continuous in the mixed profile.
theorem continuous_surplusObjective (out : TeamOutputs Y)
    (tech : TeamTechnology I Y acts) : Continuous (surplusObjective out tech) := by
  unfold surplusObjective
  exact continuous_finsetSum _ fun y _ => (continuous_mixtureWeights tech y).mul
    (continuous_const.sub (continuous_finsetSum _ fun a _ =>
      (continuous_profileProb a).mul continuous_const))

-- The principal's profit is continuous in the mixed profile.
theorem continuous_profitObjective (out : TeamOutputs Y) (w : TeamContract I Y)
    (tech : TeamTechnology I Y acts) : Continuous (profitObjective out w tech) := by
  unfold profitObjective
  exact continuous_finsetSum _ fun y _ => (continuous_mixtureWeights tech y).mul continuous_const

-- A continuous objective attains its supremum over the equilibria, which are a nonempty compact
-- set.
theorem exists_eq_sSup_nashEquilibria (w : TeamContract I Y)
    (tech : TeamTechnology I Y acts) {f : (∀ i, StdSimplex ℝ (acts i)) → ℝ} (hf : Continuous f) :
    ∃ σ ∈ nashEquilibria w tech, f σ = sSup (f '' nashEquilibria w tech) ∧
      ∀ τ ∈ nashEquilibria w tech, f τ ≤ f σ := by
  obtain ⟨σ, hσ, hmax⟩ := (isClosed_nashEquilibria w tech).isCompact.exists_isMaxOn
    (nashEquilibria_nonempty w tech) hf.continuousOn
  have hle : ∀ τ ∈ nashEquilibria w tech, f τ ≤ f σ := fun τ hτ => isMaxOn_iff.1 hmax τ hτ
  refine ⟨σ, hσ, ?_, hle⟩
  refine (IsGreatest.csSup_eq ⟨Set.mem_image_of_mem f hσ, ?_⟩).symm
  rintro _ ⟨τ, hτ, rfl⟩
  exact hle τ hτ

end Existence

open Convexity in
/-- **Robust moral hazard in teams.** A principal motivates the agents $i$ of a finite nonempty
set $I$, whose joint output $y$ lies in a finite set $Y$, with value $v(y)$, a worst output $y_0$
with $v(y_0) = \min v(Y) = 0$, and $\max v(Y) > 0$. A *technology* $(A, c, F)$ consists of
finite nonempty action sets $A_i$, costs $c_i(a_i) \ge 0$ depending only on agent $i$'s own
action, and output distributions $F(a)$ on $Y$. A *contract* is $w : Y \to \mathbb{R}_+^I$, and
it is *budget balanced* if $\sum_i w_i(y) = v(y)$ for all $y$. For a contract $w$ and a
technology $A$, the mixed Nash equilibria $E(w, A)$ of the game in which agent $i$'s payoff is
$\mathbb{E}_{F(a)}[w_i(y)] - c_i(a_i)$ form a nonempty compact set, and the expected surplus
$\mathbb{E}_{F(\sigma)}\bigl[v(y) - \sum_a \sigma(a) \sum_i c_i(a_i)\bigr]$ and the expected
profit $\mathbb{E}_{F(\sigma)}\bigl[v(y) - \sum_i w_i(y)\bigr]$ are continuous in the mixed
profile $\sigma$, so they attain their maxima $S(w, A)$ and $V(w, A)$ over $E(w, A)$. The
principal knows a technology $A^0$ with a zero-cost action for each agent. The *surplus
guarantee* and the *profit guarantee* of $w$ are the infima $S(w)$ and $V(w)$ of $S(w, A)$ and
$V(w, A)$ over the finite technologies $A \supseteq A^0$ that agree with $A^0$ on $A^0$. The
contract *aligns the agents' interests* if for all agents $i, j$ and all distributions $F, G$
on $Y$, $\mathbb{E}_F[w_i(y)] > \mathbb{E}_G[w_i(y)]$ implies
$\mathbb{E}_F[w_j(y)] \ge \mathbb{E}_G[w_j(y)]$.

Here the value, for the outputs `out`, the known technology `known` and the contract `w`, is
the pair of guarantees `surplusGuarantee` and `profitGuarantee` with the pair of conditions
`BudgetBalanced` and `AlignsAgentsInterests`, each condition also written out. The infima
range over the technologies whose action sets lie in the universe of the known ones. For every
technology with action sets in that universe, the value also records that `nashEquilibria` is
nonempty and compact, and that `surplusObjective` and `profitObjective` are continuous and
attain on it their suprema `surplusValue` and `profitValue`.

Source's version: Dai and Toikka set up the model, with risk-neutral parties, a finite output
set, its value and worst output, technologies, limited-liability contracts, budget balance and a
known technology with a zero-cost action for each agent. They consider every finite technology
containing the known action profiles and agreeing with it there, define $S(w, A)$ and
$V(w, A)$ as maxima over the mixed equilibria, which exist as the technology is finite, and
define $S(w)$ and $V(w)$ as the infima over those technologies (Section 2); Definition 3.1
defines interest alignment. That the set of equilibria is compact and that the maxima are
attained is derived here.

Source: T. Dai and J. Toikka, "Robust incentives for teams", Econometrica 90(4) (2022),
1583–1613, the published version on Toikka's page (the version read): Section 2 (pp. 1585–1587)
and Definition 3.1 (p. 1587). -/
noncomputable def robustMoralHazardInTeams {I Y : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] [Fintype Y] {acts0 : I → Type u} [∀ i, Fintype (acts0 i)]
    [∀ i, Nonempty (acts0 i)] (out : TeamOutputs Y) (known : KnownTechnology I Y acts0)
    (w : TeamContract I Y) :
    {P : (ℝ × ℝ) × (Prop × Prop) //
      P.1.1 = surplusGuarantee out w known ∧ P.1.2 = profitGuarantee out w known ∧
      (P.2.1 ↔ BudgetBalanced out w) ∧ (P.2.1 ↔ ∀ y, ∑ i, w.pay y i = out.value y) ∧
      (P.2.2 ↔ (AlignsAgentsInterests I Y out).1 w) ∧
      (P.2.2 ↔ ∀ (i j : I) (F G : StdSimplex ℝ Y),
        expectedPay w i F > expectedPay w i G → expectedPay w j F ≥ expectedPay w j G) ∧
      ∀ (acts : I → Type u) [∀ i, Fintype (acts i)] [∀ i, Nonempty (acts i)]
        (tech : TeamTechnology I Y acts),
        (nashEquilibria w tech).Nonempty ∧ IsCompact (nashEquilibria w tech) ∧
        Continuous (surplusObjective out tech) ∧ Continuous (profitObjective out w tech) ∧
        (∃ σ ∈ nashEquilibria w tech, surplusObjective out tech σ = surplusValue out w tech ∧
          ∀ τ ∈ nashEquilibria w tech, surplusObjective out tech τ ≤ surplusObjective out tech σ) ∧
        (∃ σ ∈ nashEquilibria w tech, profitObjective out w tech σ = profitValue out w tech ∧
          ∀ τ ∈ nashEquilibria w tech,
            profitObjective out w tech τ ≤ profitObjective out w tech σ)} :=
  ⟨((surplusGuarantee out w known, profitGuarantee out w known),
      (BudgetBalanced out w, (AlignsAgentsInterests I Y out).1 w)),
    rfl, rfl, Iff.rfl, Iff.rfl, Iff.rfl, (AlignsAgentsInterests I Y out).2 w,
    fun _ _ _ tech => ⟨nashEquilibria_nonempty w tech, (isClosed_nashEquilibria w tech).isCompact,
      continuous_surplusObjective out tech, continuous_profitObjective out w tech,
      exists_eq_sSup_nashEquilibria w tech (continuous_surplusObjective out tech),
      exists_eq_sSup_nashEquilibria w tech (continuous_profitObjective out w tech)⟩⟩

end WantedExt.Economics.RobustMoralHazardTeamsWanted
