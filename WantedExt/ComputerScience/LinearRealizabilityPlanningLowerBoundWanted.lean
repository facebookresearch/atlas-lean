/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Planning lower bound under linear realizability of the optimal state values

In infinite-horizon total-cost planning with local simulator access, exact linear
realizability of `v⋆` does not prevent an exponential query cost: with `Θ(d)`
actions, constant suboptimality needs `Ω(2 ^ min {d, A / 2} / d)` queries per call
(Weisz, Amortila, Janzer, Abbasi-Yadkori, Jiang and Szepesvári, COLT 2021,
Theorem 3.1, proved in Appendix B; arXiv:2102.02049v3).

The grid MDP (`gridMDP`), features (`gridFeatures`) and optimal values (`optVal`)
are the paper's Appendix B construction on `{-1, 0, 1}^d` with `2 * d + 1` actions
and `d + 1` features. A local planner is a strategy with perfect recall
(`PlanStrat`): every step sees the full trajectory and all earlier calls'
records. Its queries (`PlanStrat.IsLocal`) stay within visited or returned
states across all calls, and its per-call query budget is the fuel `β`
(`PlanStrat.run`), where the output action may depend on all `β` responses.
Calling it at every visited state induces a joint process over trajectories and
call records (`PlanStrat.jointLaw`) whose total expected cost gap to the optimum
is the suboptimality. `planning_query_lower_bound` states the explicit finite
bound and its asymptotic consequence.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open Cslib.Algorithms.Lean.MarkovDecision
open scoped ENNReal BigOperators

namespace MathlibExt.ComputerScience.LinearRealizabilityPlanningLowerBoundWanted

universe u

/-- Ternary coordinate values, as reals: `0 ↦ -1`, `1 ↦ 0`, `2 ↦ 1`. -/
def triVal : Fin 3 → ℝ := fun i => (i.val : ℝ) - 1

/-- Goal coordinates, as reals: `false ↦ -1`, `true ↦ 1`. -/
def goalVal : Bool → ℝ := fun b => if b then 1 else -1

/-- States: the `d`-dimensional grid `{-1, 0, 1}^d`, coded as `Fin d → Fin 3`. -/
abbrev Grid (d : ℕ) := Fin d → Fin 3

/-- Actions: one stay action plus increment/decrement per coordinate, `2 * d + 1`
in all, decoded by `actCoord` (`0` stays). -/
abbrev Act (d : ℕ) := Fin (2 * d + 1)

/-- Decode an action: value `0` stays; otherwise `j = a - 1` gives coordinate
`j / 2` and direction (`j` odd increments). -/
def actCoord (d : ℕ) (a : Act d) : Option (Fin d × Bool) :=
  if h : a.val = 0 then none
  else
    have ha := a.2;
    have hj : (a.val - 1) / 2 < d := by omega;
    some (⟨(a.val - 1) / 2, hj⟩, decide ((a.val - 1) % 2 = 1))

/-- Increment a ternary coordinate, saturating at `2` (i.e. at `1`). -/
def triIncr : Fin 3 → Fin 3
  | i => if h : i.val < 2 then ⟨i.val + 1, by omega⟩ else i

/-- Decrement a ternary coordinate, saturating at `0` (i.e. at `-1`). -/
def triDecr : Fin 3 → Fin 3
  | i => if h : 0 < i.val then ⟨i.val - 1, by have hi := i.2; omega⟩ else i

/-- Deterministic grid dynamics: stay put, or move one coordinate by one step. -/
def gridNext (d : ℕ) (s : Grid d) (a : Act d) : Grid d :=
  match actCoord d a with
  | none => s
  | some (i, true) => Function.update s i (triIncr (s i))
  | some (i, false) => Function.update s i (triDecr (s i))

/-- A goal in `{-1, 1}^d`, coded by `Bool`, as a grid state
(`false ↦ 0`, `true ↦ 2`). -/
def goalState (d : ℕ) (goal : Fin d → Bool) : Grid d :=
  fun i => if goal i then 2 else 0

/-- Stage cost: `1 / d`, except staying put in the goal state, which is free. -/
noncomputable def gridCost (d : ℕ) (goal : Fin d → Bool) (s : Grid d) (a : Act d) : ℝ :=
  match actCoord d a with
  | none => if s = goalState d goal then 0 else ((d : ℝ)⁻¹)
  | some _ => ((d : ℝ)⁻¹)

/-- The deterministic grid MDP with goal `goal`: rewards are negated costs. -/
noncomputable def gridMDP (d : ℕ) (goal : Fin d → Bool) : MDP (Grid d) (Act d) ℝ where
  reward s a := -(gridCost d goal s a)
  prob s a s' := if s' = gridNext d s a then 1 else 0

/-- Features `φ(s) = (1, s_1 / d, …, s_d / d)`, of dimension `d + 1`. -/
noncomputable def gridFeatures (d : ℕ) (s : Grid d) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Matrix.vecCons (1 : ℝ) (fun i : Fin d => triVal (s i) / (d : ℝ)))

/-- The optimal value function: negated `ℓ¹` distance to the goal, scaled by
`1 / d`. -/
noncomputable def optVal (d : ℕ) (goal : Fin d → Bool) (s : Grid d) : ℝ :=
  -(∑ i, |triVal (s i) - goalVal (goal i)|) / (d : ℝ)

/-- The start state `(0, …, 0)`. -/
def gridStart (d : ℕ) : Grid d := fun _ => 1

/-- One planner move: query the simulator at a state-action pair, or output an
action. -/
inductive PlanMove (S A : Type u) where
  | query : S → A → PlanMove S A
  | act : A → PlanMove S A

/-- A query transcript: queries paired with `(reward, next state, next feature)`
responses. -/
abbrev Transcript (S A F : Type u) := List ((S × A) × (ℝ × S × F))

/-- Next states appearing in a transcript's responses. -/
def Transcript.seen {S A F : Type u} : Transcript S A F → List S
  | [] => []
  | q :: T => q.2.2.1 :: Transcript.seen T

/-- Records of earlier planner calls: the feature seen at each call and its
final transcript. Every later step receives all of them, so the planner has
perfect recall across calls. -/
abbrev PastCalls (S A F : Type u) := List (F × Transcript S A F)

/-- Next states appearing across earlier calls' transcripts. -/
def PastCalls.seen {S A F : Type u} : PastCalls S A F → List S
  | [] => []
  | r :: R => Transcript.seen r.2 ++ PastCalls.seen R

/-- All states appearing in a finite history, from the initial state onward. -/
def historyStates {S A : Type u} : (t : ℕ) → History S A t → List S
  | 0, s => [s]
  | t + 1, h => historyStates t h.1 ++ [h.2.2]

/-- A planner strategy with perfect recall: given the time, the full
state-action history, the records of all earlier calls, the current feature and
the current call's transcript so far, a law over the next move. Earlier
transcripts and features persist across calls, and randomness may correlate
through them. The MDP enters only through the responses in the transcripts. -/
structure PlanStrat (S A F : Type u) where
  step : (t : ℕ) → History S A t → PastCalls S A F → F → Transcript S A F →
    PMF (PlanMove S A)

/-- Locality: every queried state appeared in the trajectory, in an earlier
call's responses, or in the current transcript. -/
def PlanStrat.IsLocal {S A F : Type u} (σ : PlanStrat S A F) : Prop :=
  ∀ (t : ℕ) (h : History S A t) (past : PastCalls S A F) (feat : F)
    (T : Transcript S A F) (m : PlanMove S A),
    m ∈ PMF.support (σ.step t h past feat T) →
    ∀ (s : S) (a : A), m = PlanMove.query s a →
      s ∈ historyStates t h ∨ s ∈ PastCalls.seen past ∨ s ∈ Transcript.seen T

/-- Run a strategy against a deterministic simulator with `fuel` queries left.
Fuel decrements only on queries; with no fuel left the strategy still chooses
the output action, and only a further query falls back to the default action. -/
noncomputable def PlanStrat.runAux {S A F : Type u} (σ : PlanStrat S A F)
    (sim : S → A → (ℝ × S × F)) (t : ℕ) (h : History S A t)
    (past : PastCalls S A F) (feat : F) (a₀ : A) :
    ℕ → Transcript S A F → PMF (Transcript S A F × A)
  | 0, T =>
      PMF.bind (σ.step t h past feat T) fun m =>
        match m with
        | PlanMove.query _ _ => PMF.pure (T, a₀)
        | PlanMove.act a => PMF.pure (T, a)
  | fuel + 1, T =>
      PMF.bind (σ.step t h past feat T) fun m =>
        match m with
        | PlanMove.query s a =>
            PlanStrat.runAux σ sim t h past feat a₀ fuel (T ++ [((s, a), sim s a)])
        | PlanMove.act a => PMF.pure (T, a)

/-- Run a strategy from an empty transcript with query budget `β`: at most `β`
simulator calls are made, and the output action may depend on all `β`
responses. The worst-case per-state query cost is at most `β` by construction. -/
noncomputable def PlanStrat.run {S A F : Type u} (σ : PlanStrat S A F)
    (sim : S → A → (ℝ × S × F)) (t : ℕ) (h : History S A t)
    (past : PastCalls S A F) (feat : F) (β : ℕ) (a₀ : A) :
    PMF (Transcript S A F × A) :=
  σ.runAux sim t h past feat a₀ β []

/-- Transition law of a stochastic MDP as a PMF. -/
noncomputable def transPMF {S A : Type u} [Fintype S] [Fintype A]
    (M : MDP S A ℝ) (hM : M.Stochastic) (s : S) (a : A) : PMF S :=
  PMF.ofFintype (fun s' => ENNReal.ofReal (M.prob s a s')) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s' _ => hM.1 s a s'),
      hM.2 s a, ENNReal.ofReal_one])

/-- The joint law over trajectory prefixes and planner call records, from `s₀`.
At each stage the planner runs with full recall of earlier calls, its record is
appended, and the environment transitions. -/
noncomputable def PlanStrat.jointLaw {S A F : Type u} [Fintype S] [Fintype A]
    [DecidableEq S] (σ : PlanStrat S A F) (M : MDP S A ℝ) (hM : M.Stochastic)
    (sim : S → A → (ℝ × S × F)) (feat : S → F) (β : ℕ) (a₀ : A) (s₀ : S) :
    (t : ℕ) → PMF (History S A t × PastCalls S A F)
  | 0 => PMF.pure (s₀, [])
  | t + 1 =>
      PMF.bind (σ.jointLaw M hM sim feat β a₀ s₀ t) fun j =>
        PMF.bind (σ.run sim t j.1 j.2 (feat (History.last t j.1)) β a₀) fun pa =>
          PMF.bind (transPMF M hM (History.last t j.1) pa.2) fun s' =>
            PMF.pure ((j.1, pa.2, s'), j.2 ++ [(feat (History.last t j.1), pa.1)])

/-- Expected stage cost of the joint planner–environment process, from `s₀`, at
stage `t`. -/
noncomputable def expectedCostJoint {S A F : Type u} [Fintype S] [Fintype A]
    [DecidableEq S] (σ : PlanStrat S A F) (M : MDP S A ℝ) (hM : M.Stochastic)
    (sim : S → A → (ℝ × S × F)) (feat : S → F) (β : ℕ) (a₀ : A) (s₀ : S)
    (cost : S → A → ℝ) (t : ℕ) : ℝ≥0∞ :=
  ∑' j : (History S A t × (A × S)) × PastCalls S A F,
    σ.jointLaw M hM sim feat β a₀ s₀ (t + 1) j *
      ENNReal.ofReal (cost (History.last t j.1.1) j.1.2.1)

/-- Total expected cost of the joint planner–environment process from `s₀`, over
the infinite horizon. -/
noncomputable def totalCostJoint {S A F : Type u} [Fintype S] [Fintype A]
    [DecidableEq S] (σ : PlanStrat S A F) (M : MDP S A ℝ) (hM : M.Stochastic)
    (sim : S → A → (ℝ × S × F)) (feat : S → F) (β : ℕ) (a₀ : A) (s₀ : S)
    (cost : S → A → ℝ) : ℝ≥0∞ :=
  ∑' t : ℕ, expectedCostJoint σ M hM sim feat β a₀ s₀ cost t

/-- Expected stage cost of a history policy, from `s₀`, at stage `t`. -/
noncomputable def expectedCost {S A : Type u} [Fintype S] [Fintype A]
    [DecidableEq S] (M : MDP S A ℝ) (hM : M.Stochastic) {available : S → Set A}
    (pol : HistoryPolicy available) (s₀ : S) (cost : S → A → ℝ) (t : ℕ) : ℝ≥0∞ :=
  ∑ p : History S A t × (A × S),
    HistoryPolicy.law M hM pol s₀ (t + 1) p *
      ENNReal.ofReal (cost (History.last t p.1) p.2.1)

/-- Total expected cost of a history policy from `s₀`, over the infinite
horizon. -/
noncomputable def totalCost {S A : Type u} [Fintype S] [Fintype A]
    [DecidableEq S] (M : MDP S A ℝ) (hM : M.Stochastic) {available : S → Set A}
    (pol : HistoryPolicy available) (s₀ : S) (cost : S → A → ℝ) : ℝ≥0∞ :=
  ∑' t : ℕ, expectedCost M hM pol s₀ cost t

/-- The deterministic simulator: reward, next state and next feature. -/
noncomputable def simOf (d : ℕ) (goal : Fin d → Bool) :
    Grid d → Act d → (ℝ × Grid d × EuclideanSpace ℝ (Fin (d + 1))) :=
  fun s a =>
    ((gridMDP d goal).reward s a, gridNext d s a, gridFeatures d (gridNext d s a))

/-- The joint trajectory-and-records law induced by a strategy on the grid MDP
with goal `goal`. -/
noncomputable def jointLawGrid (d : ℕ) (goal : Fin d → Bool)
    (σ : PlanStrat (Grid d) (Act d) (EuclideanSpace ℝ (Fin (d + 1))))
    (hM : (gridMDP d goal).Stochastic) (β : ℕ) (a₀ : Act d) (t : ℕ) :
    PMF (History (Grid d) (Act d) t ×
      PastCalls (Grid d) (Act d) (EuclideanSpace ℝ (Fin (d + 1)))) :=
  σ.jointLaw (gridMDP d goal) hM (simOf d goal) (gridFeatures d) β a₀
    (gridStart d) t

/-- Total expected cost of the joint process induced by a strategy on the grid
MDP with goal `goal`. Suboptimality is its gap to the optimum `1`. -/
noncomputable def jointTotalCost (d : ℕ) (goal : Fin d → Bool)
    (σ : PlanStrat (Grid d) (Act d) (EuclideanSpace ℝ (Fin (d + 1))))
    (hM : (gridMDP d goal).Stochastic) (β : ℕ) (a₀ : Act d) : ℝ≥0∞ :=
  totalCostJoint σ (gridMDP d goal) hM (simOf d goal) (gridFeatures d) β a₀
    (gridStart d) (gridCost d goal)

/-- Finite histories over measurable states and actions are measurable. -/
instance historyMeasurableSpace {S A : Type u} [MeasurableSpace S]
    [MeasurableSpace A] (t : ℕ) : MeasurableSpace (History S A t) := by
  induction t with
  | zero => exact inferInstanceAs (MeasurableSpace S)
  | succ t ih => exact inferInstanceAs (MeasurableSpace (History S A t × (A × S)))

/-- Transcripts carry the discrete measurable space. -/
instance transcriptMeasurableSpace {S A F : Type u} :
    MeasurableSpace (Transcript S A F) := ⊤

/-- Earlier-call records carry the discrete measurable space. -/
instance pastCallsMeasurableSpace {S A F : Type u} :
    MeasurableSpace (PastCalls S A F) := ⊤

/-- **Planning lower bound under linear realizability of `v⋆`.** Fix `d ≥ 1` and
a local planner with perfect recall (`PlanStrat.IsLocal`) with worst-case
per-state query cost at most `β` (the fuel in `PlanStrat.run`, where the output
action may depend on all `β` responses). There is a deterministic featurized MDP
on the grid `{-1, 0, 1}^d` (`gridMDP`) with at most `2 * d + 1` actions and
features of dimension `d + 1` (`gridFeatures`) such that `v⋆` (`optVal`) is
exactly linearly realizable, takes values in `[-2, 0]`, the feature vectors have
`2`-norm at most `√2`, the parameter of `v⋆` has `2`-norm at most `√(d + 1)`,
and the joint planner–environment process (`PlanStrat.jointLaw`) has
suboptimality `δ ≥ (1 / 2) * (⌊2 ^ (d - 1) / (d * (β + 1))⌋ - 1)`.
In particular `δ ≤ 1 / 2` forces `2 ^ min {d, A / 2} / d ≤ 6 * (β + 1)`.

The bounds `√2`, `√(d + 1)` and `6` are the paper's `O(1)`, `O(√d)` and `Ω`
claims made explicit; optimality is stated over all history-dependent policies,
hence in particular over the admissible ones.

Source: G. Weisz, P. Amortila, B. Janzer, Y. Abbasi-Yadkori, N. Jiang and
Cs. Szepesvári, "On Query-efficient Planning in MDPs under Linear Realizability
of the Optimal State-value Function", Conference on Learning Theory (COLT 2021),
PMLR 134:4355–4385, Theorem 3.1 with proof in Appendix B; arXiv:2102.02049v3,
https://arxiv.org/abs/2102.02049v3. -/
public theorem_wanted planning_query_lower_bound
    (d : ℕ) (hd : 1 ≤ d) (β : ℕ)
    (σ : PlanStrat (Grid d) (Act d) (EuclideanSpace ℝ (Fin (d + 1))))
    (hσ : σ.IsLocal) (a₀ : Act d) :
    ∃ goal : Fin d → Bool,
      (let M := gridMDP d goal;
      Fintype.card (Act d) ≤ 2 * d + 1
      ∧ M.Stochastic
      ∧ (∀ (s : Grid d) (a : Act d) (s' : Grid d),
          M.prob s a s' = (if s' = gridNext d s a then 1 else 0))
      ∧ (∀ (s : Grid d) (a : Act d), M.reward s a ≤ 0)
      ∧ ∀ hM : M.Stochastic,
        (∀ t : ℕ,
          IsProbabilityMeasure
            (jointLawGrid d goal σ hM β a₀ t).toMeasure)
        ∧ (∀ (pol : HistoryPolicy (S := Grid d) (A := Act d) (fun _ => Set.univ))
            (s : Grid d),
            ENNReal.ofReal (-(optVal d goal s)) ≤
              totalCost M hM pol s (gridCost d goal))
        ∧ (∃ pol : HistoryPolicy (S := Grid d) (A := Act d) (fun _ => Set.univ),
            ∀ s : Grid d,
              totalCost M hM pol s (gridCost d goal) =
                ENNReal.ofReal (-(optVal d goal s)))
        ∧ (optVal d goal (gridStart d) = -1)
        ∧ (∀ s : Grid d, optVal d goal s ∈ Set.Icc (-2) 0)
        ∧ (∀ s : Grid d, ‖gridFeatures d s‖ ≤ Real.sqrt 2)
        ∧ (∃ θ : EuclideanSpace ℝ (Fin (d + 1)),
            (∀ s : Grid d, optVal d goal s = inner ℝ (gridFeatures d s) θ)
            ∧ ‖θ‖ ≤ Real.sqrt ((d : ℝ) + 1))
        ∧ ((1 / 2 : ℝ≥0∞) *
            ((⌊((2 ^ (d - 1) : ℕ) : ℝ) / ((d : ℝ) * ((β : ℝ) + 1))⌋₊ : ℝ≥0∞) - 1)
            ≤ jointTotalCost d goal σ hM β a₀ - 1)
        ∧ (jointTotalCost d goal σ hM β a₀ - 1 ≤ 1 / 2 →
            (((2 ^ min d (Fintype.card (Act d) / 2) : ℕ)) : ℝ) / (d : ℝ) ≤
              6 * ((β : ℝ) + 1)))

end MathlibExt.ComputerScience.LinearRealizabilityPlanningLowerBoundWanted
