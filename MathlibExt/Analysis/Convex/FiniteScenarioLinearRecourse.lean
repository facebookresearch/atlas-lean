/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Analysis.Convex.LinearProgrammingDuality
import MathlibExt.Analysis.Convex.LinearProgrammingWeakDuality

/-!
# Finite-scenario linear recourse

For finitely many scenarios with nonnegative weights and feasible, bounded-below recourse at every
feasible first-stage decision, the nested and shared-decision linear programs have equal
extended-real infima. A feasible joint decision minimizes exactly when its first stage minimizes
the nested cost and its positive-weight recourse decisions minimize their scenario costs. Every
first-stage minimizer lifts to a joint minimizer. For weights summing to one, the relaxation with
independent first-stage decisions by scenario gives a lower bound on the shared-decision value.

## References

* Alexander Shapiro, Darinka Dentcheva, and Andrzej Ruszczyński, *Lectures on Stochastic
  Programming: Modeling and Theory*, MPS-SIAM Series on Optimization 9, SIAM and MPS (2009),
  §1.3.1, pp. 9–10, equations (1.23)–(1.25), for the finite-demand inventory special case of
  the nested and shared-decision formulations.
  <https://bpb-us-e1.wpmucdn.com/sites.gatech.edu/dist/4/1470/files/2021/03/SPbook.pdf>
-/

public section

namespace MathlibExt.Analysis.Convex

open scoped BigOperators Matrix

/-- **Data of a two-stage linear program.** Real matrix and vector data for scenarios `S`, with
`n` first-stage variables, `k` first-stage inequalities, and `m s` recourse equalities in `d s`
variables in scenario `s`. This structure imposes no sign or normalization conditions on the
weights and no feasibility or boundedness assumptions on the constraints. The finite-demand
inventory model of Shapiro, Dentcheva, and Ruszczyński, *Lectures on Stochastic Programming:
Modeling and Theory* (2009), §1.3.1, is a special case. -/
structure TwoStageLinearProgram (S : Type*) (n k : ℕ) (m d : S → ℕ) where
  /-- **First-stage constraint matrix.** `A` multiplies the common first-stage decision. -/
  A : Matrix (Fin k) (Fin n) ℝ
  /-- **First-stage bound.** `b` is the componentwise upper bound on `A *ᵥ x`. -/
  b : Fin k → ℝ
  /-- **First-stage cost vector.** `c` is dotted with the first-stage decision. -/
  c : Fin n → ℝ
  /-- **Recourse constraint matrices.** `W s` multiplies the recourse decision in scenario `s`. -/
  W : (s : S) → Matrix (Fin (m s)) (Fin (d s)) ℝ
  /-- **Recourse right-hand-side offsets.** `h s` is the constant term in scenario `s`. -/
  h : (s : S) → Fin (m s) → ℝ
  /-- **Transfer matrices.** The recourse right hand side in scenario `s` is `h s - T s *ᵥ x`. -/
  T : (s : S) → Matrix (Fin (m s)) (Fin n) ℝ
  /-- **Recourse cost vectors.** `q s` is dotted with the recourse decision in scenario `s`. -/
  q : (s : S) → Fin (d s) → ℝ
  /-- **Scenario weights.** `p s` weights scenario `s`, with no assumption on the weights. -/
  p : S → ℝ

namespace TwoStageLinearProgram

variable {S : Type*} {n k : ℕ} {m d : S → ℕ} (P : TwoStageLinearProgram S n k m d)

/-- **Feasible first-stage decisions.** Real vectors satisfying the componentwise inequality
`A *ᵥ x ≤ b`, with no separate sign restriction on `x`. -/
def firstStageFeasible : Set (Fin n → ℝ) := {x | P.A *ᵥ x ≤ P.b}

/-- **Feasible recourse decisions.** At `x` in scenario `s`, real nonnegative vectors satisfying
`W s *ᵥ y = h s - T s *ᵥ x`; no first-stage feasibility condition is imposed here. -/
def recourseFeasible (s : S) (x : Fin n → ℝ) : Set (Fin (d s) → ℝ) :=
  {y | P.W s *ᵥ y = P.h s - P.T s *ᵥ x ∧ 0 ≤ y}

/-- **Recourse value.** At `x` in scenario `s`, the real `sInf` of the image of the recourse
feasible set under `y ↦ q s ⬝ᵥ y`. This is a real infimum when that image is nonempty and
bounded below. -/
noncomputable def recourseValue (s : S) (x : Fin n → ℝ) : ℝ :=
  sInf ((fun y => P.q s ⬝ᵥ y) '' P.recourseFeasible s x)

/-- **Nested first-stage cost.** For finitely many scenarios, the first-stage linear cost plus the
weighted sum of real recourse values, defined for any first-stage vector. -/
noncomputable def firstStageCost [Fintype S] (x : Fin n → ℝ) : ℝ :=
  P.c ⬝ᵥ x + ∑ s, P.p s * P.recourseValue s x

/-- **Shared-decision feasible set.** Pairs of a feasible first-stage vector `x` and one feasible
recourse decision per scenario, all using the same `x`. -/
def jointFeasible : Set ((Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)) :=
  {z | z.1 ∈ P.firstStageFeasible ∧ ∀ s, z.2 s ∈ P.recourseFeasible s z.1}

/-- **Shared-decision linear cost.** For finitely many scenarios, the common first-stage cost
plus the weighted sum of linear recourse costs, defined on all tuples. -/
noncomputable def jointCost [Fintype S] (z : (Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)) : ℝ :=
  P.c ⬝ᵥ z.1 + ∑ s, P.p s * (P.q s ⬝ᵥ z.2 s)

/-- **Scenario-dependent feasible set.** Pairs of first-stage and recourse families such that in
every scenario the first-stage decision is feasible and its recourse decision is feasible there. -/
def relaxedFeasible : Set ((S → Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)) :=
  {z | ∀ s, z.1 s ∈ P.firstStageFeasible ∧ z.2 s ∈ P.recourseFeasible s (z.1 s)}

/-- **Scenario-dependent linear cost.** For finitely many scenarios, the weighted sum of each
scenario's first-stage and recourse costs, defined on all pairs of decision families. -/
noncomputable def relaxedCost [Fintype S]
    (z : (S → Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)) : ℝ :=
  ∑ s, P.p s * (P.c ⬝ᵥ z.1 s + P.q s ⬝ᵥ z.2 s)

/-- **First-stage feasibility criterion.** A first-stage vector is feasible exactly when it
satisfies the componentwise upper bound `A *ᵥ x ≤ b`. -/
theorem mem_firstStageFeasible {x : Fin n → ℝ} : x ∈ P.firstStageFeasible ↔ P.A *ᵥ x ≤ P.b := by
  unfold firstStageFeasible
  rfl

/-- **Recourse feasibility criterion.** A vector is feasible recourse for `s` at `x` exactly when
it satisfies the scenario equality and is componentwise nonnegative. -/
theorem mem_recourseFeasible {s : S} {x : Fin n → ℝ} {y : Fin (d s) → ℝ} :
    y ∈ P.recourseFeasible s x ↔ P.W s *ᵥ y = P.h s - P.T s *ᵥ x ∧ 0 ≤ y := by
  unfold recourseFeasible
  rfl

/-- **Real infimum formula for recourse.** At any `x` and `s`, the recourse value equals the real
`sInf` of the set of linear costs of feasible recourse decisions. -/
theorem recourseValue_eq_sInf (s : S) (x : Fin n → ℝ) :
    P.recourseValue s x = sInf ((fun y => P.q s ⬝ᵥ y) '' P.recourseFeasible s x) := by
  unfold recourseValue
  rfl

/-- **Cost formula for the nested problem.** With finitely many scenarios, the cost at any `x`
equals its linear first-stage cost plus the sum of weighted recourse values. -/
theorem firstStageCost_eq [Fintype S] (x : Fin n → ℝ) :
    P.firstStageCost x = P.c ⬝ᵥ x + ∑ s, P.p s * P.recourseValue s x := by
  unfold firstStageCost
  rfl

/-- **Shared-decision feasibility criterion.** A pair is jointly feasible exactly when its common
first stage is feasible and each scenario's recourse is feasible at that first stage. -/
theorem mem_jointFeasible {z : (Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)} :
    z ∈ P.jointFeasible ↔ z.1 ∈ P.firstStageFeasible ∧ ∀ s, z.2 s ∈ P.recourseFeasible s z.1 := by
  unfold jointFeasible
  rfl

/-- **Cost formula for a shared decision.** With finitely many scenarios, the cost at any tuple
is the common first-stage cost plus the sum of weighted linear recourse costs. -/
theorem jointCost_eq [Fintype S] (z : (Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)) :
    P.jointCost z = P.c ⬝ᵥ z.1 + ∑ s, P.p s * (P.q s ⬝ᵥ z.2 s) := by
  unfold jointCost
  rfl

/-- **Scenario-dependent feasibility criterion.** A pair of families is feasible for the relaxation
exactly when in every scenario both the first-stage decision and its recourse are feasible. -/
theorem mem_relaxedFeasible {z : (S → Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)} :
    z ∈ P.relaxedFeasible ↔ ∀ s, z.1 s ∈ P.firstStageFeasible ∧
      z.2 s ∈ P.recourseFeasible s (z.1 s) := by
  unfold relaxedFeasible
  rfl

/-- **Cost formula for the relaxation.** With finitely many scenarios, the cost at any pair of
families equals the sum of weighted first-stage plus recourse costs per scenario. -/
theorem relaxedCost_eq [Fintype S] (z : (S → Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)) :
    P.relaxedCost z = ∑ s, P.p s * (P.c ⬝ᵥ z.1 s + P.q s ⬝ᵥ z.2 s) := by
  unfold relaxedCost
  rfl

-- Apply public LP duality to the two inequalities encoding the recourse equality.
private lemma exists_recourse_cost_eq_sInf {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (r : Fin m → ℝ) (q : Fin d → ℝ)
    (hfeas : {y | W *ᵥ y = r ∧ 0 ≤ y}.Nonempty)
    (hbdd : BddBelow ((fun y => q ⬝ᵥ y) '' {y | W *ᵥ y = r ∧ 0 ≤ y})) :
    ∃ y, W *ᵥ y = r ∧ 0 ≤ y ∧
      q ⬝ᵥ y = sInf ((fun z => q ⬝ᵥ z) '' {z | W *ᵥ z = r ∧ 0 ≤ z}) := by
  let B : Matrix (Fin (m + m)) (Fin d) ℝ :=
    Matrix.of (fun j i => Fin.append (fun k => W k i) (fun k => -W k i) j)
  let b := Fin.append r (-r)
  have hblock (y : Fin d → ℝ) : (∀ j, (B *ᵥ y) j ≤ b j) ↔ W *ᵥ y = r := by
    have left (i : Fin m) : (B *ᵥ y) (Fin.castAdd m i) ≤ b (Fin.castAdd m i) ↔
        (W *ᵥ y) i ≤ r i := by
      simp only [B, b, Matrix.mulVec, Matrix.of_apply, Fin.append_left]
    have right (i : Fin m) : (B *ᵥ y) (Fin.natAdd m i) ≤ b (Fin.natAdd m i) ↔
        r i ≤ (W *ᵥ y) i := by
      simp only [B, b, Matrix.mulVec, Matrix.of_apply, Fin.append_right,
        ← Pi.neg_def, neg_dotProduct, Pi.neg_apply, neg_le_neg_iff]
    constructor
    · intro h
      exact funext fun i => le_antisymm ((left i).mp (h _)) ((right i).mp (h _))
    · intro h j
      refine Fin.addCases (fun i => (left i).mpr (congrFun h i).le)
        (fun i => (right i).mpr (congrFun h i).ge) j
  obtain ⟨y₀, hWy₀, hy₀⟩ := hfeas
  obtain ⟨l, hl⟩ := hbdd
  obtain ⟨y, u, hy, hBy, hu, hBu, hvalue⟩ :=
    LPDuality.strong_linear_programming_duality B b (-q) ⟨y₀, hy₀, (hblock y₀).mpr hWy₀⟩
      ⟨-l, fun z hz hBz => by
        rw [neg_dotProduct, neg_le_neg_iff]
        exact hl ⟨z, ⟨(hblock z).mp hBz, hz⟩, rfl⟩⟩
  have hWy := (hblock y).mp hBy
  refine ⟨y, hWy, hy, Eq.symm (IsLeast.csInf_eq ?_)⟩
  refine ⟨⟨y, ⟨hWy, hy⟩, rfl⟩, ?_⟩
  rintro _ ⟨z, ⟨hWz, hz⟩, rfl⟩
  have hle := LPWeakDuality.weak_linear_programming_duality B b (-q)
    hz ((hblock z).mpr hWz) hu hBu
  rw [← hvalue, neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at hle
  exact hle

variable [Fintype S]

private lemma firstStageCost_le_jointCost (hp : ∀ s, 0 ≤ P.p s)
    (hrec : ∀ x ∈ P.firstStageFeasible, ∀ s,
      BddBelow ((fun y => P.q s ⬝ᵥ y) '' P.recourseFeasible s x))
    {z : (Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)} (hz : z ∈ P.jointFeasible) :
    P.firstStageCost z.1 ≤ P.jointCost z := by
  rw [P.firstStageCost_eq, P.jointCost_eq]
  exact add_le_add_right (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (csInf_le (hrec z.1 hz.1 s) ⟨z.2 s, hz.2 s, rfl⟩) (hp s)) _

private lemma firstStageCost_eq_jointCost_iff (hp : ∀ s, 0 ≤ P.p s)
    (hrec : ∀ x ∈ P.firstStageFeasible, ∀ s,
      BddBelow ((fun y => P.q s ⬝ᵥ y) '' P.recourseFeasible s x))
    {z : (Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)} (hz : z ∈ P.jointFeasible) :
    P.firstStageCost z.1 = P.jointCost z ↔
      ∀ s, 0 < P.p s → P.q s ⬝ᵥ z.2 s = P.recourseValue s z.1 := by
  rw [P.firstStageCost_eq, P.jointCost_eq]
  have hcost (s : S) : P.recourseValue s z.1 ≤ P.q s ⬝ᵥ z.2 s :=
    csInf_le (hrec z.1 hz.1 s) ⟨z.2 s, hz.2 s, rfl⟩
  constructor
  · intro eq s hps
    by_contra hne
    have hlt : P.c ⬝ᵥ z.1 + ∑ i, P.p i * P.recourseValue i z.1 <
        P.c ⬝ᵥ z.1 + ∑ i, P.p i * (P.q i ⬝ᵥ z.2 i) := by
      refine add_lt_add_right (Finset.sum_lt_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hcost i) (hp i)) ?_) _
      exact ⟨s, Finset.mem_univ s, mul_lt_mul_of_pos_left
        (lt_of_le_of_ne (hcost s) (Ne.symm hne)) hps⟩
    exact hlt.ne eq
  · intro hs
    apply congrArg (P.c ⬝ᵥ z.1 + ·)
    apply Finset.sum_congr rfl
    intro s _
    rcases (hp s).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · rw [hs s hpos]

private lemma exists_joint_lift_cost_eq
    (hrec : ∀ x ∈ P.firstStageFeasible, ∀ s, (P.recourseFeasible s x).Nonempty ∧
      BddBelow ((fun y => P.q s ⬝ᵥ y) '' P.recourseFeasible s x))
    {x : Fin n → ℝ} (hx : x ∈ P.firstStageFeasible) :
    ∃ y, (x, y) ∈ P.jointFeasible ∧ P.firstStageCost x = P.jointCost (x, y) := by
  classical
  have hs (s : S) : ∃ y ∈ P.recourseFeasible s x, P.q s ⬝ᵥ y = P.recourseValue s x := by
    obtain ⟨y, heq, hy, hcost⟩ := exists_recourse_cost_eq_sInf (P.W s) (P.h s - P.T s *ᵥ x)
      (P.q s) (hrec x hx s).1 (hrec x hx s).2
    exact ⟨y, ⟨heq, hy⟩, hcost⟩
  choose y hy heq using hs
  refine ⟨y, ⟨hx, hy⟩, ?_⟩
  rw [P.firstStageCost_eq, P.jointCost_eq]
  simp only [heq]

/-- **Equality of nested and shared-decision values.** For finitely many scenarios with
nonnegative weights, assume feasible recourse with costs bounded below for every feasible
first-stage decision and scenario. Then the extended-real infima of the nested first-stage
and shared-decision problems coincide, with no boundedness assumption on the outer problem.
Neither weight normalization nor a nonempty first-stage feasible set is needed. This generalizes
the finite-demand inventory formulations in Shapiro, Dentcheva, and Ruszczyński, *Lectures on
Stochastic Programming: Modeling and Theory* (2009), §1.3.1, equations (1.23)–(1.25). -/
theorem firstStage_iInf_eq_joint_iInf (hp : ∀ s, 0 ≤ P.p s)
    (hrec : ∀ x ∈ P.firstStageFeasible, ∀ s, (P.recourseFeasible s x).Nonempty ∧
      BddBelow ((fun y => P.q s ⬝ᵥ y) '' P.recourseFeasible s x)) :
    (⨅ x : P.firstStageFeasible, (P.firstStageCost x : EReal)) =
      (⨅ z : P.jointFeasible, (P.jointCost z : EReal)) := by
  refine le_antisymm (le_iInf fun z => ?_) (le_iInf fun x => ?_)
  · exact (iInf_le _ ⟨z.val.1, z.property.1⟩).trans (EReal.coe_le_coe_iff.mpr
      (P.firstStageCost_le_jointCost hp (fun x hx s => (hrec x hx s).2) z.property))
  · obtain ⟨y, hy, huv⟩ := P.exists_joint_lift_cost_eq hrec x.property
    rw [huv]
    exact iInf_le (fun z : P.jointFeasible => (P.jointCost z : EReal)) ⟨(x, y), hy⟩

/-- **Characterization of shared-decision minimizers.** For finitely many scenarios with
nonnegative weights and feasible, bounded-below recourse at every feasible first-stage decision
in each scenario, a feasible joint tuple minimizes the joint cost exactly when its first-stage
component minimizes the nested cost and its recourse cost attains the recourse value in each
positive-weight scenario. Zero-weight scenarios still require feasibility but not optimality. -/
theorem isMinOn_jointCost_iff (hp : ∀ s, 0 ≤ P.p s)
    (hrec : ∀ x ∈ P.firstStageFeasible, ∀ s, (P.recourseFeasible s x).Nonempty ∧
      BddBelow ((fun y => P.q s ⬝ᵥ y) '' P.recourseFeasible s x))
    {z : (Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)} (hz : z ∈ P.jointFeasible) :
    IsMinOn P.jointCost P.jointFeasible z ↔ IsMinOn P.firstStageCost P.firstStageFeasible z.1 ∧
      ∀ s, 0 < P.p s → P.q s ⬝ᵥ z.2 s = P.recourseValue s z.1 := by
  have hle {w : (Fin n → ℝ) × ((s : S) → Fin (d s) → ℝ)} (hw : w ∈ P.jointFeasible) :=
    P.firstStageCost_le_jointCost hp (fun x hx s => (hrec x hx s).2) hw
  have heq := P.firstStageCost_eq_jointCost_iff hp (fun x hx s => (hrec x hx s).2) hz
  simp only [isMinOn_iff]
  constructor
  · intro hmin
    obtain ⟨y, hy, huv⟩ := P.exists_joint_lift_cost_eq hrec hz.1
    have hmatch : P.firstStageCost z.1 = P.jointCost z := le_antisymm (hle hz) (huv ▸ hmin _ hy)
    refine ⟨?_, heq.mp hmatch⟩
    intro x hx
    obtain ⟨y', hy', hv⟩ := P.exists_joint_lift_cost_eq hrec hx
    rw [hmatch, hv]
    exact hmin _ hy'
  · rintro ⟨hmin, hs⟩ z' hz'
    rw [← heq.mpr hs]
    exact (hmin _ hz'.1).trans (hle hz')

/-- **Lifting a first-stage minimizer.** For finitely many scenarios with nonnegative weights
and feasible, bounded-below recourse at every feasible first-stage decision in each scenario,
a feasible minimizer of the nested first-stage cost extends to a feasible minimizer of the
shared-decision cost. -/
theorem exists_joint_minimizer (hp : ∀ s, 0 ≤ P.p s)
    (hrec : ∀ x ∈ P.firstStageFeasible, ∀ s, (P.recourseFeasible s x).Nonempty ∧
      BddBelow ((fun y => P.q s ⬝ᵥ y) '' P.recourseFeasible s x))
    {x : Fin n → ℝ} (hx : x ∈ P.firstStageFeasible)
    (hmin : IsMinOn P.firstStageCost P.firstStageFeasible x) :
    ∃ y, (x, y) ∈ P.jointFeasible ∧ IsMinOn P.jointCost P.jointFeasible (x, y) := by
  obtain ⟨y, hy, hxy⟩ := P.exists_joint_lift_cost_eq hrec hx
  refine ⟨y, hy, isMinOn_iff.mpr fun z hz => ?_⟩
  rw [← hxy]
  exact ((isMinOn_iff.mp hmin) _ hz.1).trans
    (P.firstStageCost_le_jointCost hp (fun x hx s => (hrec x hx s).2) hz)

/-- **Scenario-dependent relaxation bound.** For finitely many scenarios with weights summing
to one, the extended-real infimum with a separate first-stage decision per scenario is no
larger than the shared-decision infimum. No sign or feasibility hypotheses are needed: each
feasible shared decision has a scenario-dependent copy of the same cost. -/
theorem relaxed_iInf_le_joint_iInf (hp_sum : ∑ s, P.p s = 1) :
    (⨅ z : P.relaxedFeasible, (P.relaxedCost z : EReal)) ≤
      (⨅ z : P.jointFeasible, (P.jointCost z : EReal)) := by
  apply le_iInf
  intro z
  let z' : P.relaxedFeasible := ⟨(fun _ => z.val.1, z.val.2),
    fun s => ⟨z.property.1, z.property.2 s⟩⟩
  have hz' : P.relaxedCost z' = P.jointCost z := by
    rw [P.relaxedCost_eq, P.jointCost_eq]
    simp only [z', mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
  rw [← hz']
  exact iInf_le _ z'

end TwoStageLinearProgram

end MathlibExt.Analysis.Convex
