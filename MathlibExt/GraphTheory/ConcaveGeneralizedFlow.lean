/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Order.WithBot
public import Mathlib.Topology.Order.WithTop

/-!
# Concave generalized flow problem

A finite directed network where each arc carries flow within capacities and a
concave gain function maps entering flow to leaving flow (possibly `-∞`), each
node has a demand, and pseudoflows are scored by nodal excess: the sink
formulation maximizes the sink's excess, the symmetric formulation minimizes
the penalty-weighted excess discrepancy.
-/

set_option autoImplicit false

public section

open scoped BigOperators

namespace WantedExt.GraphTheory.ConcaveGeneralizedFlowProblemWanted

/-- **Feasibility and optimality specifications for generalized flows.** The sink objective
maximizes finite sink excess subject to the other node inequalities; the symmetric objective
minimizes weighted nonnegative slacks covering all deficits.

Source: L. A. Végh, *Concave generalized flows with applications to market equilibria*,
[§2, pp. 574–575](https://personal.lse.ac.uk/veghl/papers/vegh-concave-genflow.pdf#page=2). -/
structure ConcaveGeneralizedFlowFormulations (V : Type*) [Fintype V] [DecidableEq V]
    (E : Finset (V × V)) (capLower capUpper : ↥E → ℝ)
    (gain : ↥E → ℝ → WithBot ℝ) (demand : V → ℝ) (sink : V)
    (penalty : V → ℝ) where
  /-- A capacity-respecting vector of arc inputs. -/
  IsPseudoflow : (↥E → ℝ) → Prop
  pseudoflow_iff : ∀ f : ↥E → ℝ,
    IsPseudoflow f ↔ ∀ e : ↥E, capLower e ≤ f e ∧ f e ≤ capUpper e
  /-- Incoming delivered flow minus outgoing flow and node demand, possibly $-\infty$. -/
  excess : (↥E → ℝ) → V → WithBot ℝ
  excess_eq : ∀ f : ↥E → ℝ, ∀ i : V,
    excess f i =
      (∑ e ∈ Finset.univ.filter (fun e : ↥E => e.val.2 = i), gain e (f e)) +
        ↑(-(∑ e ∈ Finset.univ.filter (fun e : ↥E => e.val.1 = i), f e) - demand i)
  /-- Feasibility for the problem with a distinguished sink. -/
  IsSinkFeasible : (↥E → ℝ) → Prop
  sinkFeasible_iff : ∀ f : ↥E → ℝ,
    IsSinkFeasible f ↔
      IsPseudoflow f ∧ (∀ i : V, i ≠ sink → 0 ≤ excess f i) ∧ ⊥ < excess f sink
  /-- Feasible flow with maximal excess at the distinguished sink. -/
  IsSinkOptimal : (↥E → ℝ) → Prop
  sinkOptimal_iff : ∀ f : ↥E → ℝ,
    IsSinkOptimal f ↔
      IsSinkFeasible f ∧
        ∀ g : ↥E → ℝ, IsSinkFeasible g → excess g sink ≤ excess f sink
  /-- Discrepancy cost of a vector of nodal slacks. -/
  symmetricCost : (V → ℝ) → ℝ
  symmetricCost_eq : ∀ lam : V → ℝ, symmetricCost lam = ∑ i, penalty i * lam i
  /-- A pseudoflow and nonnegative slacks covering its nodal deficits. -/
  IsSymmetricFeasible : (↥E → ℝ) → (V → ℝ) → Prop
  symmetricFeasible_iff : ∀ f : ↥E → ℝ, ∀ lam : V → ℝ,
    IsSymmetricFeasible f lam ↔
      IsPseudoflow f ∧ (∀ i : V, 0 ≤ lam i) ∧ ∀ i : V, 0 ≤ excess f i + ↑(lam i)
  /-- A feasible pair of minimum discrepancy cost. -/
  IsSymmetricOptimal : (↥E → ℝ) → (V → ℝ) → Prop
  symmetricOptimal_iff : ∀ f : ↥E → ℝ, ∀ lam : V → ℝ,
    IsSymmetricOptimal f lam ↔
      IsSymmetricFeasible f lam ∧
        ∀ g : ↥E → ℝ, ∀ mu : V → ℝ,
          IsSymmetricFeasible g mu → symmetricCost lam ≤ symmetricCost mu

end WantedExt.GraphTheory.ConcaveGeneralizedFlowProblemWanted


namespace MathlibExt.GraphTheory.ConcaveFlow

open Finset Set
open WantedExt.GraphTheory.ConcaveGeneralizedFlowProblemWanted

/-- **Data for a capacitated network with concave arc gains.** Each oriented arc has a closed
capacity interval and a continuous nondecreasing gain on that interval. The gain may equal
$-\infty$; between inputs of finite gain it dominates linear interpolation. Vertices carry
real demands and strictly positive discrepancy penalties, and one vertex is the sink.

Source: L. A. Végh, *Concave generalized flows with applications to market equilibria*,
[§2, pp. 574–575](https://personal.lse.ac.uk/veghl/papers/vegh-concave-genflow.pdf#page=2). -/
structure Network (V : Type*) where
  /-- The ordered pairs indexing the arcs. -/
  arcs : Finset (V × V)
  oriented : ∀ i j, (i, j) ∈ arcs → i ≠ j ∧ (j, i) ∉ arcs
  /-- Lower capacity on each arc. -/
  lo : arcs → ℝ
  /-- Upper capacity on each arc. -/
  hi : arcs → ℝ
  bounds : ∀ e, lo e ≤ hi e
  /-- The amount received at the head as a function of the amount sent at the tail. -/
  gain : arcs → ℝ → WithBot ℝ
  continuous : ∀ e, ContinuousOn (gain e) (Icc (lo e) (hi e))
  monotone : ∀ e, MonotoneOn (gain e) (Icc (lo e) (hi e))
  concave : ∀ e x, x ∈ Icc (lo e) (hi e) → ∀ y, y ∈ Icc (lo e) (hi e) →
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → ∀ gx gy : ℝ,
      gain e x = ↑gx → gain e y = ↑gy → (↑(a * gx + b * gy) : WithBot ℝ) ≤ gain e (a * x + b * y)
  /-- Node demands, with a negative demand representing a supply. -/
  demand : V → ℝ
  /-- The distinguished vertex in the sink formulation. -/
  sink : V
  /-- Cost per unit of unmet demand at each vertex. -/
  penalty : V → ℝ
  positive : ∀ i, 0 < penalty i

variable {V : Type*} [Fintype V] [DecidableEq V] (N : Network V)

-- The same endpoint accounting works on the enlarged graph used in the reduction.
private def balance {A W : Type*} [Fintype A] [DecidableEq W] (tail head : A → W)
    (sent : A → ℝ) (received : A → WithBot ℝ) (demand : W → ℝ) (i : W) : WithBot ℝ :=
  (∑ e ∈ univ.filter (fun e ↦ head e = i), received e) +
    ↑(-(∑ e ∈ univ.filter (fun e ↦ tail e = i), sent e) - demand i)

/-- **The optimization formulations associated with bundled network data.** A pseudoflow respects
every capacity interval. Feasibility in the sink problem requires nonnegative excess away from
the sink and finite sink excess, which is maximized. In the symmetric problem a nonnegative
slack at each vertex covers its excess deficit and the weighted sum of slacks is minimized.

Source: L. A. Végh, *Concave generalized flows with applications to market equilibria*,
[§2, pp. 574–575](https://personal.lse.ac.uk/veghl/papers/vegh-concave-genflow.pdf#page=2). -/
noncomputable def Network.formulations :
    ConcaveGeneralizedFlowFormulations V N.arcs N.lo N.hi N.gain N.demand N.sink N.penalty := by
  let P := fun f : N.arcs → ℝ ↦ ∀ e, N.lo e ≤ f e ∧ f e ≤ N.hi e
  let ex := fun f : N.arcs → ℝ ↦ balance (fun e : N.arcs ↦ e.val.1) (fun e ↦ e.val.2) f
    (fun e ↦ N.gain e (f e)) N.demand
  let S := fun f ↦ P f ∧ (∀ i, i ≠ N.sink → 0 ≤ ex f i) ∧ ⊥ < ex f N.sink
  let C := fun l : V → ℝ ↦ ∑ i, N.penalty i * l i
  let F := fun f (l : V → ℝ) ↦ P f ∧ (∀ i, 0 ≤ l i) ∧ ∀ i, 0 ≤ ex f i + ↑(l i)
  exact ⟨P, fun _ ↦ Iff.rfl, ex, fun _ _ ↦ rfl, S, fun _ ↦ Iff.rfl,
    fun f ↦ S f ∧ ∀ g, S g → ex g N.sink ≤ ex f N.sink, fun _ ↦ Iff.rfl,
    C, fun _ ↦ rfl, F, fun _ _ ↦ Iff.rfl,
    fun f l ↦ F f l ∧ ∀ g u, F g u → C l ≤ C u, fun _ _ ↦ Iff.rfl⟩

end MathlibExt.GraphTheory.ConcaveFlow

namespace WantedExt.GraphTheory.ConcaveGeneralizedFlowProblemWanted

-- Preserve the wanted’s anonymous instance binder; the explicit sink already witnesses it.
/-- **The concave generalized flow problem.** In a finite directed network with no loops,
parallel arcs or opposite arcs, each arc $ij$ admits inputs $l_{ij}\le f_{ij}\le u_{ij}$.
Its continuous, nondecreasing, concave gain $\Gamma_{ij}$ is real or $-\infty$. The excess
$e_i$ is the total gain delivered to $i$ minus the total flow sent from $i$ and its demand $b_i$.
The sink formulation maximizes $e_t$ subject to $e_t>-\infty$ and $e_i\ge0$ for $i\ne t$.
The symmetric formulation minimizes $\sum_i M_i\lambda_i$ over flows within the same bounds
and slacks $\lambda_i\ge0$ with $e_i+\lambda_i\ge0$ at every node, where all $M_i>0$.

Source: L. A. Végh, *Concave generalized flows with applications to market equilibria*,
[§2, pp. 574–575](https://personal.lse.ac.uk/veghl/papers/vegh-concave-genflow.pdf#page=2),
for the two formulations. The distinguished sink guarantees a nonempty vertex set. -/
@[expose, nolint unusedArguments]
noncomputable def concaveGeneralizedFlowProblem (V : Type*) [Fintype V]
    [DecidableEq V] [Nonempty V] (E : Finset (V × V))
    (noOpposite : ∀ i j : V, (i, j) ∈ E → i ≠ j ∧ (j, i) ∉ E)
    (capLower capUpper : ↥E → ℝ)
    (cap_le : ∀ e : ↥E, capLower e ≤ capUpper e)
    (gain : ↥E → ℝ → WithBot ℝ)
    (gain_continuous :
      ∀ e : ↥E, ContinuousOn (gain e) (Set.Icc (capLower e) (capUpper e)))
    (gain_monotone :
      ∀ e : ↥E, MonotoneOn (gain e) (Set.Icc (capLower e) (capUpper e)))
    (gain_concave : ∀ e : ↥E, ∀ x ∈ Set.Icc (capLower e) (capUpper e),
      ∀ y ∈ Set.Icc (capLower e) (capUpper e), ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a + b = 1 → ∀ gx gy : ℝ, gain e x = ↑gx → gain e y = ↑gy →
      (↑(a * gx + b * gy) : WithBot ℝ) ≤ gain e (a * x + b * y))
    (demand : V → ℝ) (sink : V) (penalty : V → ℝ)
    (penalty_pos : ∀ i : V, 0 < penalty i) :
    ConcaveGeneralizedFlowFormulations V E capLower capUpper gain demand sink
      penalty :=
  (⟨E, noOpposite, capLower, capUpper, cap_le, gain, gain_continuous, gain_monotone,
    gain_concave, demand, sink, penalty, penalty_pos⟩ :
    MathlibExt.GraphTheory.ConcaveFlow.Network V).formulations

end WantedExt.GraphTheory.ConcaveGeneralizedFlowProblemWanted

namespace MathlibExt.GraphTheory.ConcaveFlow

open Finset Set
variable {V : Type*} [Fintype V] [DecidableEq V] (N : Network V)

private theorem finite_excess (f : N.arcs → ℝ) (i : V) :
    N.formulations.excess f i ≠ ⊥ ↔ ∀ e : N.arcs, e.val.2 = i → N.gain e (f e) ≠ ⊥ := by
  rw [N.formulations.excess_eq, WithBot.add_ne_bot]
  simp only [ne_eq, WithBot.sum_eq_bot_iff, WithBot.coe_ne_bot,
    not_false_eq_true, and_true,
    mem_filter, Finset.mem_univ, true_and, not_exists, not_and]

private noncomputable def deficit (f : N.arcs → ℝ) (i : V) :=
  max 0 (-(N.formulations.excess f i).unbotD 0)

private theorem slack_iff (z : WithBot ℝ) (s : ℝ) :
    (0 ≤ s ∧ 0 ≤ z + ↑s) ↔ z ≠ ⊥ ∧ max 0 (-z.unbotD 0) ≤ s := by
  cases z with
  | bot => simp
  | coe r =>
    simp only [WithBot.unbotD_coe, ne_eq, WithBot.coe_ne_bot, not_false_eq_true, true_and,
      max_le_iff,
      ← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe]; constructor <;> rintro ⟨h, k⟩ <;>
        exact ⟨h, by linarith⟩

private theorem feasible_iff (f : N.arcs → ℝ) (l : V → ℝ) :
    N.formulations.IsSymmetricFeasible f l ↔ N.formulations.IsPseudoflow f ∧
      (∀ e, N.gain e (f e) ≠ ⊥) ∧ ∀ i, deficit N f i ≤ l i := by
  rw [N.formulations.symmetricFeasible_iff]; constructor
  · rintro ⟨hf, h₀, hex⟩
    have key i := (slack_iff _ _).mp ⟨h₀ i, hex i⟩
    exact ⟨hf, fun e ↦ (finite_excess N f e.val.2).mp (key _).1 e rfl, fun i ↦ (key i).2⟩
  · rintro ⟨hf, hg, hl⟩
    have key i := (slack_iff _ _).mpr ⟨(finite_excess N f i).mpr (fun e _ ↦ hg e), hl i⟩
    exact ⟨hf, fun i ↦ (key i).1, fun i ↦ (key i).2⟩

/-- **Feasibility at the upper-capacity vector and optimal discrepancy slacks.** Some
pseudoflow admits finite slacks exactly when every arc has finite gain at its upper capacity.
For any fixed feasible flow the coordinatewise smallest slack is the positive part of minus
its excess. It is the unique cheapest slack vector for that flow, since each penalty is positive.

Source: L. A. Végh, *Concave generalized flows with applications to market equilibria*,
[§2, pp. 574–575](https://personal.lse.ac.uk/veghl/papers/vegh-concave-genflow.pdf#page=2),
for the discrepancy objective and the exclusion of $-\infty$ gains. The upper-capacity test
and fixed-flow uniqueness are derived here. -/
theorem Network.discrepancy_slacks :
    ((∃ f l, N.formulations.IsSymmetricFeasible f l) ↔ ∀ e, N.gain e (N.hi e) ≠ ⊥) ∧
    ∀ f l, N.formulations.IsSymmetricFeasible f l →
      let least := fun i ↦ max 0 (-(N.formulations.excess f i).unbotD 0)
      N.formulations.IsSymmetricFeasible f least ∧ (∀ i, least i ≤ l i) ∧
        (N.formulations.symmetricCost least ≤ N.formulations.symmetricCost l) ∧
        (N.formulations.symmetricCost least = N.formulations.symmetricCost l ↔ l = least) := by
  constructor
  · constructor
    · rintro ⟨f, l, h⟩; obtain ⟨hf, fin, _⟩ := (feasible_iff N f l).mp h
      have box := (N.formulations.pseudoflow_iff f).mp hf
      intro e bot
      exact fin e (le_bot_iff.mp (bot ▸ N.monotone e (box e) ⟨N.bounds e, le_rfl⟩ (box e).2))
    · intro fin
      exact ⟨N.hi, deficit N N.hi, (feasible_iff ..).mpr ⟨(N.formulations.pseudoflow_iff _).mpr
        (fun e ↦ ⟨N.bounds e, le_rfl⟩), fin, fun _ ↦ le_rfl⟩⟩
  · intro f l h least
    obtain ⟨hf, fin, hl⟩ := (feasible_iff N f l).mp h
    have mono (i : V) : N.penalty i * least i ≤ N.penalty i * l i :=
      mul_le_mul_of_nonneg_left (hl i) (N.positive i).le
    refine ⟨(feasible_iff ..).mpr ⟨hf, fin, fun _ ↦ le_rfl⟩, hl, ?_, ?_⟩
    · simp only [N.formulations.symmetricCost_eq]; exact sum_le_sum (fun i _ ↦ mono i)
    · constructor
      · intro eq; funext i
        simp only [N.formulations.symmetricCost_eq] at eq
        have h := (sum_eq_sum_iff_of_le (fun i _ ↦ mono i)).mp eq i (mem_univ i)
        exact (mul_left_cancel₀ (N.positive i).ne' h).symm
      · rintro rfl; rfl

-- A finite value of every incoming gain gives an ordinary real excess; the lower bound
-- also applies with larger, possibly extended-valued, received amounts.
private def realBalance (f delivered : N.arcs → ℝ) (i : V) : ℝ :=
  (∑ e ∈ univ.filter (fun e : N.arcs ↦ e.val.2 = i), delivered e) -
    (∑ e ∈ univ.filter (fun e : N.arcs ↦ e.val.1 = i), f e) - N.demand i

private theorem balance_lower (f g : N.arcs → ℝ) (h : ∀ e, ↑(g e) ≤ N.gain e (f e)) (i : V) :
    (↑(realBalance N f g i) : WithBot ℝ) ≤ N.formulations.excess f i := by
  rw [N.formulations.excess_eq]; unfold realBalance
  rw [show ∀ a b c : ℝ, a - b - c = a + (-b - c) by intros; ring, WithBot.coe_add, WithBot.coe_sum]
  exact add_le_add_left (sum_le_sum (fun e _ ↦ h e)) _

private theorem balance_value (f g : N.arcs → ℝ) (h : ∀ e, N.gain e (f e) = ↑(g e)) (i : V) :
    N.formulations.excess f i = ↑(realBalance N f g i) := by
  rw [N.formulations.excess_eq]; simp_rw [h]; rw [← WithBot.coe_sum, ← WithBot.coe_add]
  congr 1; unfold realBalance; ring

private theorem mix_excess {f g : N.arcs → ℝ} (hf : N.formulations.IsPseudoflow f)
    (hg : N.formulations.IsPseudoflow g) (ef : ∀ i, N.formulations.excess f i ≠ ⊥)
    (eg : ∀ i, N.formulations.excess g i ≠ ⊥) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    let z := fun e ↦ a * f e + b * g e
    N.formulations.IsPseudoflow z ∧ ∀ i,
      (↑(a * (N.formulations.excess f i).unbotD 0 + b * (N.formulations.excess g i).unbotD 0) :
        WithBot ℝ)
        ≤ N.formulations.excess z i := by
  intro z
  have fbox := (N.formulations.pseudoflow_iff f).mp hf
  have gbox := (N.formulations.pseudoflow_iff g).mp hg
  choose r hr using fun e : N.arcs ↦
    WithBot.ne_bot_iff_exists.mp ((finite_excess N f e.val.2).mp (ef _) e rfl)
  choose s hs using fun e : N.arcs ↦
    WithBot.ne_bot_iff_exists.mp ((finite_excess N g e.val.2).mp (eg _) e rfl)
  constructor
  · apply (N.formulations.pseudoflow_iff _).mpr; intro e
    exact convex_Icc _ _ (fbox e) (gbox e) ha hb hab
  · intro i
    rw [balance_value N f r (fun e ↦ (hr e).symm), balance_value N g s (fun e ↦ (hs e).symm)]
    simp only [WithBot.unbotD_coe]
    have bound := balance_lower N z (fun e ↦ a * r e + b * s e) (fun e ↦
      N.concave e _ (fbox e) _ (gbox e) a b ha hb hab _ _ (hr e).symm (hs e).symm) i
    convert bound using 2
    simp only [realBalance, z, sum_add_distrib, ← mul_sum]; linear_combination -N.demand i * hab

private theorem slack_lower (z : WithBot ℝ) (l : ℝ) : 0 ≤ z + ↑l ↔ ↑(-l) ≤ z := by
  cases z with
  | bot => simp
  | coe e =>
    rw [← WithBot.coe_add, ← WithBot.coe_zero, WithBot.coe_le_coe, WithBot.coe_le_coe]
    constructor <;> intro h <;> linarith

private theorem lower_mix {f g : N.arcs → ℝ} {r s : V → ℝ} (hf : N.formulations.IsPseudoflow f)
    (hg : N.formulations.IsPseudoflow g) (ef : ∀ i, ↑(r i) ≤ N.formulations.excess f i)
    (eg : ∀ i, ↑(s i) ≤ N.formulations.excess g i) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    let z := fun e ↦ a * f e + b * g e
    N.formulations.IsPseudoflow z ∧
      ∀ i, (↑(a * r i + b * s i) : WithBot ℝ) ≤ N.formulations.excess z i := by
  have fin {w : WithBot ℝ} {q : ℝ} (h : ↑q ≤ w) : w ≠ ⊥ :=
    ne_bot_of_gt ((WithBot.bot_lt_coe q).trans_le h)
  obtain ⟨box, ex⟩ := mix_excess N hf hg (fun i ↦ fin (ef i)) (fun i ↦ fin (eg i)) a b ha hb hab
  exact ⟨box, fun i ↦ (WithBot.coe_le_coe.mpr (add_le_add
    (mul_le_mul_of_nonneg_left (WithBot.le_unbotD (ef i)) ha)
    (mul_le_mul_of_nonneg_left (WithBot.le_unbotD (eg i)) hb))).trans (ex i)⟩

/-- **Convex feasible regions for the two concave flow objectives.** Feasible pairs of flows
and discrepancy slacks form a convex set. So do pairs consisting of a sink-feasible flow and
a real lower bound on its sink excess: the sink objective has a convex hypograph on its
feasible domain, even when a boundary input of an arc has gain $-\infty$.

Source: L. A. Végh, *Concave generalized flows with applications to market equilibria*,
[§2, pp. 574–575](https://personal.lse.ac.uk/veghl/papers/vegh-concave-genflow.pdf#page=2),
for convexity with one-sided excess constraints and the symmetric slack formulation. The
explicit product-space hypograph and slack-set statements are derived here. -/
theorem Network.convex_formulations :
    Convex ℝ {p : (N.arcs → ℝ) × (V → ℝ) | N.formulations.IsSymmetricFeasible p.1 p.2} ∧
    Convex ℝ {p : (N.arcs → ℝ) × ℝ | N.formulations.IsSinkFeasible p.1 ∧
      (↑p.2 : WithBot ℝ) ≤ N.formulations.excess p.1 N.sink} := by
  constructor
  · rintro ⟨f, l⟩ hf ⟨g, k⟩ hg a b ha hb hab
    obtain ⟨pf, pl, ef⟩ := (N.formulations.symmetricFeasible_iff ..).mp hf
    obtain ⟨pg, pk, eg⟩ := (N.formulations.symmetricFeasible_iff ..).mp hg
    obtain ⟨pz, ez⟩ := lower_mix N pf pg (fun i ↦ (slack_lower ..).mp (ef i))
      (fun i ↦ (slack_lower ..).mp (eg i)) a b ha hb hab
    apply (N.formulations.symmetricFeasible_iff ..).mpr
    refine ⟨pz, fun i ↦ add_nonneg (mul_nonneg ha (pl i)) (mul_nonneg hb (pk i)),
      fun i ↦ (slack_lower ..).mpr ?_⟩
    convert ez i using 2; change -(a * l i + b * k i) = _; ring
  · rintro ⟨f, r⟩ ⟨hf, er⟩ ⟨g, s⟩ ⟨hg, es⟩ a b ha hb hab
    obtain ⟨pf, ef, _⟩ := (N.formulations.sinkFeasible_iff _).mp hf
    obtain ⟨pg, eg, _⟩ := (N.formulations.sinkFeasible_iff _).mp hg
    let bound (q : ℝ) (i : V) := if i = N.sink then q else 0
    have atBound (q : ℝ) (u : V → WithBot ℝ) (hs : ↑q ≤ u N.sink) (ho : ∀ i, i ≠ N.sink → 0 ≤ u i) :
        ∀ i, ↑(bound q i) ≤ u i := by
      intro i; by_cases h : i = N.sink
      · simpa [bound, h] using hs
      · simpa [bound, h] using ho i h
    obtain ⟨pz, ez⟩ := lower_mix N pf pg (atBound r _ er ef) (atBound s _ es eg) a b ha hb hab
    have hs := ez N.sink; simp only [bound, ite_true] at hs
    refine ⟨(N.formulations.sinkFeasible_iff _).mpr
      ⟨pz, fun i hi ↦ ?_, (WithBot.bot_lt_coe _).trans_le hs⟩, hs⟩
    change 0 ≤ N.formulations.excess (fun e ↦ a * f e + b * g e) i
    simpa [bound, hi] using ez i

-- An explicit incidence-preserving indexing of the old arcs and the new funding arcs.
private def ends : N.arcs ⊕ V → Option V × Option V
  | .inl e => (some e.val.1, some e.val.2)
  | .inr i => (none, some i)

omit [Fintype V] [DecidableEq V] in
private theorem ends_inj : Function.Injective (ends N) := by
  rintro (e|i) (d|j) eq <;> simp only [ends, Prod.mk.injEq, Option.some.injEq,
    reduceCtorEq, false_and, Sum.inl.injEq, Sum.inr.injEq, true_and] at eq ⊢
  · exact Subtype.ext (Prod.ext eq.1 eq.2)
  · exact eq

private def extendedArcs : Finset (Option V × Option V) := univ.image (ends N)

private noncomputable def index : (N.arcs ⊕ V) ≃ ↥(extendedArcs N) :=
  Equiv.ofBijective (fun e ↦ ⟨ends N e, mem_image_of_mem _ (Finset.mem_univ _)⟩) ⟨
    fun _ _ eq ↦ ends_inj N (congrArg Subtype.val eq), by
      rintro ⟨p, hp⟩; obtain ⟨e, _, eq⟩ := mem_image.mp hp; exact ⟨e, Subtype.ext eq⟩⟩

private theorem orientation (i j : Option V) (h : (i, j) ∈ extendedArcs N) :
    i ≠ j ∧ (j, i) ∉ extendedArcs N := by
  obtain ⟨e, _, eq⟩ := mem_image.mp h
  cases e with
  | inl e =>
    obtain ⟨⟨x, y⟩, he⟩ := e; cases eq
    obtain ⟨ne, rev⟩ := N.oriented _ _ he
    refine ⟨fun h ↦ ne (Option.some.inj h), ?_⟩
    intro bad; obtain ⟨d, _, eq⟩ := mem_image.mp bad
    cases d with
    | inl d =>
      obtain ⟨⟨z, w⟩, hd⟩ := d
      simp only [ends, Prod.mk.injEq, Option.some.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq; exact rev hd
    | inr a => simp [ends] at eq
  | inr v =>
    cases eq; refine ⟨by simp, ?_⟩
    intro bad; obtain ⟨d, _, eq⟩ := mem_image.mp bad; cases d <;> simp [ends] at eq

/-- **A funding sink for discrepancy minimization with finite capacities.** For a budget
$C\ge0$, retain every original arc and add a fresh sink with an arc to each old node $i$.
That arc carries a payment in $[0,C]$ and delivers the payment divided by $M_i$. The new
sink has zero demand; all original demands and gains, including $-\infty$, are unchanged.

Source: L. A. Végh, *Concave generalized flows with applications to market equilibria*,
[§2, p. 575](https://personal.lse.ac.uk/veghl/papers/vegh-concave-genflow.pdf#page=3), for the new
sink and the reciprocal-penalty arcs. The finite payment cap is a refinement proved here. -/
noncomputable def Network.fundingExtension (C : ℝ) (hc : 0 ≤ C) : Network (Option V) where
  arcs := extendedArcs N
  oriented := orientation N
  lo e := Sum.elim N.lo (fun _ ↦ 0) ((index N).symm e)
  hi e := Sum.elim N.hi (fun _ ↦ C) ((index N).symm e)
  bounds e := by cases (index N).symm e with
                 | inl e => exact N.bounds e
                 | inr _ => exact hc
  gain e := Sum.elim N.gain (fun i (x : ℝ) ↦ (↑(x / N.penalty i) : WithBot ℝ)) ((index N).symm e)
  continuous e := by
    cases (index N).symm e with
    | inl e => exact N.continuous e
    | inr i => exact (WithBot.continuous_coe.comp (continuous_id.div_const _)).continuousOn
  monotone e := by
    cases (index N).symm e with
    | inl e => exact N.monotone e
    | inr i => exact fun _ _ _ _ h ↦
      WithBot.coe_le_coe.mpr (div_le_div_of_nonneg_right h (N.positive i).le)
  concave e := by
    cases (index N).symm e with
    | inl e => exact N.concave e
    | inr i =>
      intro x _ y _ a b _ _ _ gx gy hx hy
      change (↑(x / N.penalty i) : WithBot ℝ) = ↑gx at hx
      change (↑(y / N.penalty i) : WithBot ℝ) = ↑gy at hy
      obtain rfl := WithBot.coe_inj.mp hx; obtain rfl := WithBot.coe_inj.mp hy
      apply WithBot.coe_le_coe.mpr; apply le_of_eq; ring
  demand := Option.elim' 0 N.demand
  sink := none
  penalty := fun _ ↦ 1
  positive := fun _ ↦ zero_lt_one

private noncomputable def liftFlow (f : N.arcs → ℝ) (l : V → ℝ) : extendedArcs N → ℝ :=
  fun e ↦ Sum.elim f (fun i ↦ N.penalty i * l i) ((index N).symm e)

private theorem sum_arcs {B : Type*} [AddCommMonoid B] (v : extendedArcs N → B) :
    ∑ e, v e = (∑ e : N.arcs, v (index N (.inl e))) + ∑ i : V, v (index N (.inr i)) := by
  rw [← Fintype.sum_sum_type (fun z ↦ v (index N z))]; exact (Equiv.sum_comp (index N) v).symm

private theorem split_balance {W : Type*} [DecidableEq W] (tail head : extendedArcs N → W)
    (f : extendedArcs N → ℝ) (g : extendedArcs N → WithBot ℝ) (b : W → ℝ) (i : W) :
    let K := fun e ↦ if head (index N e) = i then g (index N e) else 0
    let L := fun e ↦ if tail (index N e) = i then f (index N e) else 0
    balance tail head f g b i = ((∑ e : N.arcs, K (.inl e)) + ∑ v : V, K (.inr v)) +
      ↑(-((∑ e : N.arcs, L (.inl e)) + ∑ v : V, L (.inr v)) - b i) := by
  unfold balance; simp only [sum_filter, sum_arcs N]

private theorem ext_excess (C : ℝ) (hc : 0 ≤ C) (f : N.arcs → ℝ) (l : V → ℝ) :
    let H := N.fundingExtension C hc
    (∀ i, H.formulations.excess (liftFlow N f l) (some i) = N.formulations.excess f i + ↑(l i)) ∧
      H.formulations.excess (liftFlow N f l) none = ↑(-N.formulations.symmetricCost l) := by
  intro H
  let out := liftFlow N f l
  let recv := fun e ↦ H.gain e (out e)
  have bal (i : Option V) := split_balance N (fun e ↦ e.val.1) (fun e ↦ e.val.2) out recv H.demand i
  have key (z : N.arcs ⊕ V) : ((index N z).val) = ends N z := rfl
  constructor
  · intro i; apply (bal (some i)).trans
    rw [N.formulations.excess_eq]; simp only [sum_filter]
    simp [out, recv, H, Network.fundingExtension, liftFlow, key, ends, (N.positive i).ne',
      add_right_comm]
  · apply (bal none).trans; rw [N.formulations.symmetricCost_eq]
    simp [out, recv, H, Network.fundingExtension, liftFlow, key, ends]

private theorem feasible_lift (C : ℝ) (hc : 0 ≤ C) (f : N.arcs → ℝ) (l : V → ℝ) :
    (N.fundingExtension C hc).formulations.IsSinkFeasible (liftFlow N f l) ↔
      N.formulations.IsSymmetricFeasible f l ∧ ∀ i, N.penalty i * l i ≤ C := by
  let H := N.fundingExtension C hc
  have box : H.formulations.IsPseudoflow (liftFlow N f l) ↔ N.formulations.IsPseudoflow f ∧
      ∀ i, 0 ≤ l i ∧ N.penalty i * l i ≤ C := by
    rw [H.formulations.pseudoflow_iff (liftFlow N f l), N.formulations.pseudoflow_iff]
    change (∀ e : extendedArcs N, _) ↔ _
    dsimp only [H, Network.fundingExtension, liftFlow]
    rw [← (index N).forall_congr_left (p := fun z ↦
       Sum.elim N.lo (fun _ ↦ 0) z ≤ Sum.elim f (fun i ↦ N.penalty i * l i) z ∧
      Sum.elim f (fun i ↦ N.penalty i * l i) z ≤ Sum.elim N.hi (fun _ ↦ C) z)]
    simp [N.positive]
  obtain ⟨old, fresh⟩ := ext_excess N C hc f l
  change H.formulations.IsSinkFeasible _ ↔ _
  rw [H.formulations.sinkFeasible_iff (liftFlow N f l), box, N.formulations.symmetricFeasible_iff]
  change (_ ∧ (∀ v : Option V, v ≠ none → _) ∧ ⊥ < H.formulations.excess _ none) ↔ _
  rw [fresh]; simp only [WithBot.bot_lt_coe, and_true]
  constructor
  · rintro ⟨⟨hf, hl⟩, ex⟩
    exact ⟨⟨hf, fun i ↦ (hl i).1, fun i ↦ old i ▸ ex (some i) (by simp)⟩, fun i ↦ (hl i).2⟩
  · rintro ⟨⟨hf, hl, ex⟩, cap⟩; refine ⟨⟨hf, fun i ↦ ⟨hl i, cap i⟩⟩, ?_⟩
    rintro (_|v) h
    · exact (h rfl).elim
    · rw [old]; exact ex v

/-- **Payment coordinates for the augmented sink graph.** Old arc flows are unchanged. The
payment sent from the new sink to vertex $i$ is $M_i\lambda_i$, and since $M_i>0$ every
augmented flow has a unique representation by old arc flows and a slack vector. This
coordinate change is on all real vectors, before capacity constraints are imposed.

Source: L. A. Végh, *Concave generalized flows with applications to market equilibria*,
[§2, p. 575](https://personal.lse.ac.uk/veghl/papers/vegh-concave-genflow.pdf#page=3), for the
reciprocal-penalty arcs. The coordinate bijection is derived here. -/
noncomputable def Network.fundingEquiv (C : ℝ) (hc : 0 ≤ C) :
    ((N.arcs → ℝ) × (V → ℝ)) ≃ ((N.fundingExtension C hc).arcs → ℝ) where
  toFun p := liftFlow N p.1 p.2
  invFun g := (fun e ↦ g (index N (.inl e)), fun i ↦ g (index N (.inr i)) / N.penalty i)
  left_inv := by
    rintro ⟨f, l⟩; apply Prod.ext <;> funext i <;> simp [liftFlow, (N.positive _).ne']
  right_inv g := by
    funext e; obtain ⟨u, rfl⟩ := (index N).surjective e; cases u with
    | inl e => simp [liftFlow]
    | inr i => simp [liftFlow, mul_comm (N.penalty i), (N.positive i).ne']

private theorem each_le_cost {f : N.arcs → ℝ} {l : V → ℝ}
    (h : N.formulations.IsSymmetricFeasible f l)
    (i : V) : N.penalty i * l i ≤ N.formulations.symmetricCost l := by
  rw [N.formulations.symmetricCost_eq]
  have hl := ((N.formulations.symmetricFeasible_iff ..).mp h).2.1
  exact single_le_sum (fun j _ ↦ mul_nonneg (N.positive j).le (hl j)) (Finset.mem_univ i)

/-- **Exact reduction of discrepancy minimization to a finite-capacity sink problem.** Take
any feasible reference flow with discrepancy cost $C$. Cap each new funding arc at $C$.
The new sink excess is minus the original cost, and every old excess increases by its slack.
An augmented flow is sink-feasible exactly when its original pair is feasible and each
individual payment is within the cap. Under the bijection, the two sets of optimizers agree,
not just their objective values; a more expensive feasible point need not survive the cap.

Source: L. A. Végh, *Concave generalized flows with applications to market equilibria*,
[§2, p. 575](https://personal.lse.ac.uk/veghl/papers/vegh-concave-genflow.pdf#page=3), for reducing
the symmetric formulation by arcs from a new sink with gain $1/M_i$. The reference-cost cap
and the resulting optimizer equivalence are not stated there and are proved here. -/
theorem Network.funding_reduction {f₀ : N.arcs → ℝ} {l₀ : V → ℝ}
    (ref : N.formulations.IsSymmetricFeasible f₀ l₀) :
    let C := N.formulations.symmetricCost l₀
    ∃ hc : 0 ≤ C, let H := N.fundingExtension C hc; let F := N.fundingEquiv C hc
      ∀ f l, (∀ i, H.formulations.excess (F (f, l)) (some i) = N.formulations.excess f i + ↑(l i)) ∧
      H.formulations.excess (F (f, l)) none = ↑(-N.formulations.symmetricCost l) ∧
      (H.formulations.IsSinkFeasible (F (f, l)) ↔ N.formulations.IsSymmetricFeasible f l ∧
        ∀ i, N.penalty i * l i ≤ C) ∧
      (H.formulations.IsSinkOptimal (F (f, l)) ↔ N.formulations.IsSymmetricOptimal f l) := by
  intro C
  have hc : 0 ≤ C := by
    dsimp [C]; rw [N.formulations.symmetricCost_eq]; exact sum_nonneg (fun i _ ↦
      mul_nonneg (N.positive i).le (((N.formulations.symmetricFeasible_iff ..).mp ref).2.1 i))
  refine ⟨hc, ?_⟩; intro H F f l
  have ex (g k) := ext_excess N C hc g k
  have feas (g k) := feasible_lift N C hc g k
  have eval (g k) : H.formulations.excess (F (g, k)) H.sink = ↑(-N.formulations.symmetricCost k) :=
    (ex g k).2
  refine ⟨(ex f l).1, (ex f l).2, feas f l, ?_⟩
  rw [H.formulations.sinkOptimal_iff (F (f, l)), N.formulations.symmetricOptimal_iff]
  have afford (g k) (h : N.formulations.IsSymmetricFeasible g k)
      (le : N.formulations.symmetricCost k ≤ C) :
      H.formulations.IsSinkFeasible (F (g, k)) :=
    (feas g k).mpr ⟨h, fun i ↦ (each_le_cost N h i).trans le⟩
  have compare (g k) :
      H.formulations.excess (F (g, k)) H.sink ≤ H.formulations.excess (F (f, l)) H.sink ↔
      N.formulations.symmetricCost l ≤ N.formulations.symmetricCost k := by
    rw [eval, eval, WithBot.coe_le_coe, neg_le_neg_iff]
  constructor
  · rintro ⟨valid, best⟩; refine ⟨((feas f l).mp valid).1, ?_⟩
    have refBound := (compare f₀ l₀).mp (best _ (afford f₀ l₀ ref le_rfl))
    intro g k h; by_cases cheap : N.formulations.symmetricCost k ≤ C
    · exact (compare g k).mp (best _ (afford g k h cheap))
    · exact refBound.trans (le_of_not_ge cheap)
  · rintro ⟨valid, best⟩; refine ⟨afford f l valid (best _ _ ref), ?_⟩
    intro u h; obtain ⟨⟨g, k⟩, rfl⟩ := F.surjective u
    exact (compare g k).mpr (best g k ((feas g k).mp h).1)

private theorem collect {A : Type*} [Fintype A] (endpt : A → V) (p : V → ℝ) (z : A → ℝ) :
    (∑ i, p i * ∑ e ∈ univ.filter (fun e ↦ endpt e = i), z e) = ∑ e, p (endpt e) * z e := by
  simp_rw [mul_sum]; rw [← sum_fiberwise (univ : Finset A) endpt (fun e ↦ p (endpt e) * z e)]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro e he; rw [(mem_filter.mp he).2]

private theorem price_account (f g : N.arcs → ℝ) (p : V → ℝ) :
    (∑ i, p i * realBalance N f g i) =
      (∑ e : N.arcs, (p e.val.2 * g e - p e.val.1 * f e)) - ∑ i, p i * N.demand i := by
  simp only [realBalance, mul_sub, sum_sub_distrib, collect]

private theorem price_gap (p : V → ℝ) (pot : N.arcs → ℝ) {f : N.arcs → ℝ} {l : V → ℝ}
    (feas : N.formulations.IsSymmetricFeasible f l) :
    let ex := fun i ↦ (N.formulations.excess f i).unbotD 0
    let g := fun e ↦ (N.gain e (f e)).unbotD 0
    N.formulations.symmetricCost l - ((∑ i, p i * N.demand i) - ∑ e, pot e) =
      (∑ i, (N.penalty i - p i) * l i) + (∑ i, p i * (ex i + l i)) +
        ∑ e : N.arcs, (pot e - (p e.val.2 * g e - p e.val.1 * f e)) := by
  intro ex g
  obtain ⟨_, hfin, _⟩ := (feasible_iff N f l).mp feas
  have gains (e) : N.gain e (f e) = ↑(g e) := by
    obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp (hfin e); simp [g, ← hr]
  have ev (i) : ex i = realBalance N f g i := by simp [ex, balance_value N f g gains]
  simp only [ev, sub_mul, mul_add, sum_add_distrib, sum_sub_distrib,
    N.formulations.symmetricCost_eq]
  have eq := price_account N f g p; rw [sum_sub_distrib] at eq; linarith


/-- **A price certificate for minimum flow discrepancy.** Assign vertex prices $0\le p_i\le M_i$
and an upper bound $A_{ij}$ on $p_j\Gamma_{ij}(y)-p_i y$ on the finite-gain portion of each
capacity interval. Then $B=\sum_i p_i b_i-\sum_{ij}A_{ij}$ bounds every feasible cost below.
A feasible pair attains $B$ exactly when each arc attains its upper bound and both node
complementarity products $(M_i-p_i)\lambda_i$ and $p_i(e_i+\lambda_i)$ vanish at every node.
Such a pair is globally optimal. The test uses no derivatives and does not assert the existence
of prices attaining the bound.

Source: L. A. Végh, *Concave generalized flows with applications to market equilibria*,
[§6.1, Theorem 4 and proof, p. 587](https://personal.lse.ac.uk/veghl/papers/vegh-concave-genflow.pdf#page=15),
for the conservative-label criterion (attributed there to Shigeno) and its multiplier
interpretation. The arc-upper-bound certificate and exact equality test are derived here. -/
theorem Network.price_certificate (p : V → ℝ) (pot : N.arcs → ℝ)
    (price : ∀ i, 0 ≤ p i ∧ p i ≤ N.penalty i)
    (bound : ∀ (e : N.arcs) (x : ℝ), x ∈ Icc (N.lo e) (N.hi e) →
      ∀ y : ℝ, N.gain e x = ↑y → p e.val.2 * y - p e.val.1 * x ≤ pot e)
    {f : N.arcs → ℝ} {l : V → ℝ} (feas : N.formulations.IsSymmetricFeasible f l) :
    let B := (∑ i, p i * N.demand i) - ∑ e, pot e
    let ex := fun i ↦ (N.formulations.excess f i).unbotD 0
    let g := fun e ↦ (N.gain e (f e)).unbotD 0
    B ≤ N.formulations.symmetricCost l ∧ (N.formulations.symmetricCost l = B ↔
      (∀ i, (N.penalty i - p i) * l i = 0 ∧ p i * (ex i + l i) = 0) ∧
      ∀ e : N.arcs, p e.val.2 * g e - p e.val.1 * f e = pot e) ∧
      (N.formulations.symmetricCost l = B → N.formulations.IsSymmetricOptimal f l) := by
  intro B ex g
  have nn {u z} (h : N.formulations.IsSymmetricFeasible u z) :
      (∀ i, 0 ≤ (N.penalty i - p i) * z i) ∧
      (∀ i, 0 ≤ p i * ((N.formulations.excess u i).unbotD 0 + z i)) ∧
      ∀ e : N.arcs, 0 ≤ pot e - (p e.val.2 * (N.gain e (u e)).unbotD 0 - p e.val.1 * u e) := by
    obtain ⟨box, lpos, expos⟩ := (N.formulations.symmetricFeasible_iff ..).mp h
    obtain ⟨_, fin, hl⟩ := (feasible_iff N u z).mp h
    refine ⟨fun i ↦ mul_nonneg (sub_nonneg.mpr (price i).2) (lpos i),
      fun i ↦ mul_nonneg (price i).1 ?_, ?_⟩
    · have le := le_trans (le_max_right 0 _) (hl i); linarith
    · intro e; obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp (fin e)
      rw [← hr, WithBot.unbotD_coe]
      exact sub_nonneg.mpr (bound e _ ((N.formulations.pseudoflow_iff _).mp box e) _ hr.symm)
  have low {u z} (h : N.formulations.IsSymmetricFeasible u z) :
      B ≤ N.formulations.symmetricCost z := by
    apply sub_nonneg.mp; rw [price_gap N p pot h]; obtain ⟨a, b, c⟩ := nn h
    exact add_nonneg (add_nonneg (sum_nonneg fun i _ ↦ a i) (sum_nonneg fun i _ ↦ b i))
      (sum_nonneg fun e _ ↦ c e)
  refine ⟨low feas, ?_, fun eq ↦ (N.formulations.symmetricOptimal_iff ..).mpr
    ⟨feas, fun _ _ h ↦ eq ▸ low h⟩⟩
  have gap := price_gap N p pot feas
  change N.formulations.symmetricCost l - B = _ at gap
  obtain ⟨a, b, c⟩ := nn feas
  constructor
  · intro eq; rw [eq, sub_self] at gap
    have sa := sum_nonneg (s := univ) (fun i _ ↦ a i)
    have sb := sum_nonneg (s := univ) (fun i _ ↦ b i)
    have sc := sum_nonneg (s := univ) (fun i _ ↦ c i)
    obtain ⟨sab, sc₀⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg sa sb) sc).mp gap.symm
    obtain ⟨sa₀, sb₀⟩ := (add_eq_zero_iff_of_nonneg sa sb).mp sab
    have va := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ a i)).mp sa₀
    have vb := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ b i)).mp sb₀
    have vc := (sum_eq_zero_iff_of_nonneg (fun e _ ↦ c e)).mp sc₀
    exact ⟨fun i ↦ ⟨va i (mem_univ _), vb i (mem_univ _)⟩,
      fun e ↦ (sub_eq_zero.mp (vc e (mem_univ _))).symm⟩
  · rintro ⟨verts, edges⟩
    change N.formulations.symmetricCost l - B = (∑ i, (N.penalty i - p i) * l i) +
      (∑ i, p i * (ex i + l i)) + ∑ e : N.arcs, (pot e - (p e.val.2 * g e - p e.val.1 * f e)) at gap
    simp only [fun i ↦ (verts i).1, fun i ↦ (verts i).2, edges, sub_self, sum_const_zero,
      add_zero] at gap
    exact sub_eq_zero.mp gap

end MathlibExt.GraphTheory.ConcaveFlow
