/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.IndividualFairness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.Real

/-!
# Individual fairness: the fairness linear program for total variation

The loss-minimization program of Dwork, Hardt, Pitassi, Reingold and Zemel, "Fairness through
awareness" (Figure 1, with the total variation distance as the distance `D` between outcome
distributions), and a linear formulation of it of polynomial size, which is the content of their
Lemma 2.1.

For a task metric `d` on a finite set `V` of individuals, a finite outcome set `O` and a loss
`L : V → O → ℝ`, `fairnessOpt d L` is the infimum of the expected loss
`expectedLoss L M = (card V)⁻¹ * ∑ x, ∑ a, M x a * L x a` over the classifiers `M` that are
individually fair with respect to `d` (`IsLipschitzFair d M`). The fairness constraint
`tvDist (M x) (M y) ≤ d x y` is not linear in `M`. With slack variables `t x y a` it becomes the
linear system `IsSlackFeasible d M t`, which has one constraint for each index in the finite
family `SlackCon V O`:

* `0 ≤ M x a` and `∑ a, M x a = 1` (each `M x` is a probability distribution);
* `M x a - M y a ≤ t x y a` and `M y a - M x a ≤ t x y a` (both sign bounds);
* `∑ a, t x y a ≤ 2 * d x y` (the slack sum).

Its variables, the entries of the pair `(M, t)`, are indexed by the finite family
`SlackVar V O` (`slackVars_bijective`).

Correspondence with the paper (arXiv:1104.3913v2):

* `expectedLoss` and `fairnessOpt` are the objective (2) and the optimal value `opt(I)` of
  Figure 1 for `D = D_tv`, the expectation `E_{x ∼ V}` being the uniform average over `V`.
* Lemma 2.1 (the value `opt(I)` is the optimal value of a linear program of size polynomial in
  `|V|` and `|A|`) is the conjunction of: `isLipschitzFair_iff_exists_slack` and
  `isSlackFeasible_iff` (the fair classifiers are exactly the projections of the feasible
  pairs), `fairnessOpt_eq_iInf_slack` (equal optimal values), the correspondence of optimal
  solutions (`isLipschitzFair_of_isSlackFeasible`, `isSlackFeasible_abs`,
  `expectedLoss_eq_fairnessOpt_of_isSlackFeasible`,
  `isSlackFeasible_abs_and_le_of_expectedLoss_eq_fairnessOpt`) and the sizes `card_slackVar`
  (`|V|·|A| + |V|²·|A|` variables) and `card_slackCon`
  (`|V|·|A| + |V| + 2·|V|²·|A| + |V|²` constraints).
* `exists_isLipschitzFair_expectedLoss_eq_fairnessOpt` is the attainment of the minimum in (2)
  over the fair classifiers themselves.

## Scope

* This is a semantics-preserving linear formulation of polynomial size: the same fair classifiers,
  the same optimal value and the same optimal solutions. Nothing is claimed about algorithms for
  linear programs or about running times.
* The paper writes no linear program for Figure 1 with `D = D_tv` (Lemma 2.1 has no proof
  in the paper), and a program in the variables `M x a` alone cannot have polynomial size:
  already for two individuals and `0 < r < 1`, the set of pairs of distributions at total
  variation distance at most `r` needs the `2 ^ |A| - 2` subset inequalities (each is a
  facet; this lower bound is not formalized here). The slack encoding is therefore a choice
  made here.
* The expectation over individuals is the uniform average `(card V)⁻¹ * ∑ x`; there is no weight
  vector.
* Two values are totalizations, not mathematical claims: for empty `V` the expected loss is `0`
  (since `(0 : ℝ)⁻¹ = 0`), and when no classifier is individually fair (some `d x y < 0`, or `O`
  empty while `V` is not) `fairnessOpt d L` is the infimum `0` of the empty family.
* The relative `ℓ∞` distance `D_∞` (Lemma 2.2) is not treated.
* This loss program is distinct from the bias linear program in the proof of Theorem 3.3
  (maximize `∑ x, (S x - T x) * μ_x(0)` subject to `μ_x(0) - μ_y(0) ≤ d(x, y)`,
  `μ_x(0) + μ_x(1) = 1` and `μ_x(a) ≥ 0`). Neither that
  program nor its duality with the earthmover program, by which the paper derives
  `bias ≤ d_EM` for an arbitrary metric `d`, is treated here.

## Main definitions

* `expectedLoss L M`, `fairnessOpt d L`: the objective and the optimal value of Figure 1.
* `SlackVar V O`, `SlackCon V O`: the finite index families of the variables and constraints.
* `slackVars M t`, `slackConstraint d M t c`, `IsSlackFeasible d M t`: the variable vector, the
  constraint with index `c`, and feasibility of a pair.

## References

* C. Dwork, M. Hardt, T. Pitassi, O. Reingold and R. Zemel, *Fairness through awareness*,
  Proceedings of the 3rd Innovations in Theoretical Computer Science Conference (ITCS 2012),
  214–226; arXiv:1104.3913v2, Figure 1 and Lemma 2.1.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Cslib.MachineLearning.IndividualFairness

@[expose] public section

noncomputable section

open MathlibExt.Probability.MarkovMixing (tvDist)

/-! ### The objective and the optimal value of Figure 1 -/

/-- **Expected loss of a classifier.** For a loss `L : V → O → ℝ` and a classifier
`M : V → O → ℝ` on finite sets, the expected loss with the individual `x` uniform on `V` and the
outcome `a` drawn from `M x` is `(card V)⁻¹ * ∑ x, ∑ a, M x a * L x a`, the objective
`E_{x ∼ V} E_{a ∼ μ_x} L(x, a)` of Dwork et al. (2012), Figure 1, equation (2). The average is
uniform; for empty `V` the value is the totalization `0`, since `(0 : ℝ)⁻¹ = 0`. -/
def expectedLoss {V O : Type*} [Fintype V] [Fintype O] (L : V → O → ℝ) (M : V → O → ℝ) :
    ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ x, ∑ a, M x a * L x a

/-- **Optimal value of the fairness program.** For a task metric `d` and a loss `L` on finite
sets, `fairnessOpt d L` is the infimum of `expectedLoss L M` over the classifiers `M` that are
individually fair with respect to `d` (Dwork et al. (2012), Figure 1, the value `opt(I)` for
`D = D_tv`). When no classifier is individually fair the value is the totalization `0`, the
infimum of the empty family. -/
def fairnessOpt {V O : Type*} [Fintype V] [Fintype O] (d : V → V → ℝ) (L : V → O → ℝ) : ℝ :=
  ⨅ M : {M : V → O → ℝ // IsLipschitzFair d M}, expectedLoss L M

/-- **The fairness program attains its optimum.** For a task metric `d` with `0 ≤ d x y` for
all `x, y`, a loss `L` and a nonempty finite outcome set, some classifier that is individually
fair with respect to `d` has expected loss `fairnessOpt d L`: the minimum of Dwork et al.
(2012), Figure 1, equation (2) is attained over the fair classifiers. -/
theorem exists_isLipschitzFair_expectedLoss_eq_fairnessOpt {V O : Type*} [Fintype V]
    [Fintype O] [Nonempty O] {d : V → V → ℝ} (hd : ∀ x y, 0 ≤ d x y) (L : V → O → ℝ) :
    ∃ M, IsLipschitzFair d M ∧ expectedLoss L M = fairnessOpt d L := by
  have hcoord : ∀ x : V, ∀ a : O, Continuous fun M : V → O → ℝ => M x a :=
    fun x a => continuous_apply_apply x a
  have hsumcont : ∀ x : V, Continuous fun M : V → O → ℝ => ∑ a, M x a := by
    intro x
    exact continuous_finsetSum Finset.univ (fun a _ => hcoord x a)
  have htvcont : ∀ x y : V, Continuous fun M : V → O → ℝ => tvDist (M x) (M y) := by
    intro x y
    unfold tvDist
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro o _
    apply Continuous.abs
    exact Continuous.sub (hcoord x o) (hcoord y o)
  have hlosscont : Continuous (expectedLoss L) := by
    unfold expectedLoss
    apply Continuous.const_mul
    apply continuous_finsetSum
    intro x _
    apply continuous_finsetSum
    intro a _
    exact Continuous.mul (hcoord x a) continuous_const
  have hFclosed : IsClosed {M : V → O → ℝ | IsLipschitzFair d M} := by
    have hF : {M : V → O → ℝ | IsLipschitzFair d M} =
        (⋂ x, ⋂ a, {M : V → O → ℝ | 0 ≤ M x a}) ∩
        (⋂ x, {M : V → O → ℝ | ∑ a, M x a = 1}) ∩
        (⋂ x, ⋂ y, {M : V → O → ℝ | tvDist (M x) (M y) ≤ d x y}) := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      unfold IsLipschitzFair MathlibExt.Probability.FiniteTransport.IsDist
      constructor
      · rintro ⟨hD, htv⟩
        exact ⟨⟨fun x a => (hD x).1 a, fun x => (hD x).2⟩, htv⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨fun x => ⟨h1 x, h2 x⟩, h3⟩
    rw [hF]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · apply isClosed_iInter
      intro x
      apply isClosed_iInter
      intro a
      exact isClosed_le continuous_const (hcoord x a)
    · apply isClosed_iInter
      intro x
      exact isClosed_eq (hsumcont x) continuous_const
    · apply isClosed_iInter
      intro x
      apply isClosed_iInter
      intro y
      exact isClosed_le (htvcont x y) continuous_const
  have hFsub : {M : V → O → ℝ | IsLipschitzFair d M} ⊆
      Set.univ.pi (fun _x : V => Set.univ.pi (fun _a : O => Set.Icc (0 : ℝ) 1)) := by
    intro M hM
    obtain ⟨hD, _⟩ := hM
    rw [Set.mem_pi]
    intro x _
    rw [Set.mem_pi]
    intro a _
    obtain ⟨hnn, hsum⟩ := hD x
    refine ⟨hnn a, ?_⟩
    have h := Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ a)
    rw [hsum] at h
    exact h
  have hbox : IsCompact (Set.univ.pi
      (fun _x : V => Set.univ.pi (fun _a : O => Set.Icc (0 : ℝ) 1))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  have hcompact : IsCompact {M : V → O → ℝ | IsLipschitzFair d M} :=
    hbox.of_isClosed_subset hFclosed hFsub
  have hcard : 0 < Fintype.card O := Fintype.card_pos_iff.mpr inferInstance
  have hcard' : (Fintype.card O : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hcard)
  have hne : {M : V → O → ℝ | IsLipschitzFair d M}.Nonempty := by
    refine ⟨fun _ _ => (Fintype.card O : ℝ)⁻¹, ?_⟩
    apply isLipschitzFair_const hd
    refine ⟨?_, ?_⟩
    · intro a
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · change ∑ _a : O, ((Fintype.card O : ℝ))⁻¹ = 1
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard']
  obtain ⟨M₀, hmem, hmin⟩ := hcompact.exists_isMinOn hne hlosscont.continuousOn
  rw [isMinOn_iff] at hmin
  have hfair0 : IsLipschitzFair d M₀ := hmem
  have hmin' : ∀ M : V → O → ℝ, IsLipschitzFair d M → expectedLoss L M₀ ≤ expectedLoss L M :=
    fun M hM => hmin M hM
  have : Nonempty {M : V → O → ℝ // IsLipschitzFair d M} := ⟨⟨M₀, hfair0⟩⟩
  have hbdd : BddBelow (Set.range fun M : {M : V → O → ℝ // IsLipschitzFair d M} =>
      expectedLoss L (M : V → O → ℝ)) := by
    refine ⟨expectedLoss L M₀, ?_⟩
    rintro y ⟨M, rfl⟩
    exact hmin' _ M.2
  refine ⟨M₀, hfair0, le_antisymm ?_ ?_⟩
  · unfold fairnessOpt
    exact le_ciInf (fun M => hmin' _ M.2)
  · unfold fairnessOpt
    exact ciInf_le hbdd ⟨M₀, hfair0⟩

/-! ### The slack linear system -/

/-- **Variables of the slack system.** The finite index family of the variables:
`Sum.inl (x, a)` is the probability `M x a` and `Sum.inr (x, y, a)` is the slack `t x y a`. -/
abbrev SlackVar (V O : Type*) := V × O ⊕ V × V × O

/-- **Constraints of the slack system.** The finite index family of the constraints, one index
per constraint, in the order of `slackConstraint`: `0 ≤ M x a`, `∑ a, M x a = 1`,
`M x a - M y a ≤ t x y a`, `M y a - M x a ≤ t x y a` and `∑ a, t x y a ≤ 2 * d x y`. -/
abbrev SlackCon (V O : Type*) := V × O ⊕ V ⊕ V × V × O ⊕ V × V × O ⊕ V × V

/-- **Variable vector of a pair.** The pair `(M, t)` of a classifier and slack values as one
real vector indexed by `SlackVar V O`. -/
def slackVars {V O : Type*} (M : V → O → ℝ) (t : V → V → O → ℝ) : SlackVar V O → ℝ
  | .inl (x, a) => M x a
  | .inr (x, y, a) => t x y a

/-- **The constraint with a given index.** For a task metric `d`, a classifier `M` and slack
values `t`, `slackConstraint d M t c` is the linear constraint with index `c : SlackCon V O`:
`0 ≤ M x a`, `∑ a, M x a = 1`, `M x a - M y a ≤ t x y a`, `M y a - M x a ≤ t x y a` or
`∑ a, t x y a ≤ 2 * d x y`. -/
def slackConstraint {V O : Type*} [Fintype O] (d : V → V → ℝ) (M : V → O → ℝ)
    (t : V → V → O → ℝ) : SlackCon V O → Prop
  | .inl (x, a) => 0 ≤ M x a
  | .inr (.inl x) => ∑ a, M x a = 1
  | .inr (.inr (.inl (x, y, a))) => M x a - M y a ≤ t x y a
  | .inr (.inr (.inr (.inl (x, y, a)))) => M y a - M x a ≤ t x y a
  | .inr (.inr (.inr (.inr (x, y)))) => ∑ a, t x y a ≤ 2 * d x y

/-- **Feasible pairs of the slack system.** A classifier `M` and slack values `t` form a feasible
pair for the task metric `d` when every constraint `slackConstraint d M t c`, for `c` in the
finite family `SlackCon V O`, holds. -/
def IsSlackFeasible {V O : Type*} [Fintype O] (d : V → V → ℝ) (M : V → O → ℝ)
    (t : V → V → O → ℝ) : Prop :=
  ∀ c : SlackCon V O, slackConstraint d M t c

/-- **The slack system, constraint by constraint.** A pair `(M, t)` is feasible for the task
metric `d` if and only if `0 ≤ M x a`, `∑ a, M x a = 1`, `M x a - M y a ≤ t x y a`,
`M y a - M x a ≤ t x y a` and `∑ a, t x y a ≤ 2 * d x y` for all `x, y, a`. -/
theorem isSlackFeasible_iff {V O : Type*} [Fintype O] {d : V → V → ℝ} {M : V → O → ℝ}
    {t : V → V → O → ℝ} :
    IsSlackFeasible d M t ↔ (∀ x a, 0 ≤ M x a) ∧ (∀ x, ∑ a, M x a = 1) ∧
      (∀ x y a, M x a - M y a ≤ t x y a) ∧ (∀ x y a, M y a - M x a ≤ t x y a) ∧
      ∀ x y, ∑ a, t x y a ≤ 2 * d x y := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x a
      exact h (.inl (x, a))
    · intro x
      exact h (.inr (.inl x))
    · intro x y a
      exact h (.inr (.inr (.inl (x, y, a))))
    · intro x y a
      exact h (.inr (.inr (.inr (.inl (x, y, a)))))
    · intro x y
      exact h (.inr (.inr (.inr (.inr (x, y)))))
  · rintro ⟨h1, h2, h3, h4, h5⟩ c
    cases c with
    | inl p =>
      obtain ⟨x, a⟩ := p
      exact h1 x a
    | inr c =>
      cases c with
      | inl x => exact h2 x
      | inr c =>
        cases c with
        | inl p =>
          obtain ⟨x, y, a⟩ := p
          exact h3 x y a
        | inr c =>
          cases c with
          | inl p =>
            obtain ⟨x, y, a⟩ := p
            exact h4 x y a
          | inr p =>
            obtain ⟨x, y⟩ := p
            exact h5 x y

/-- **The variables of the slack system are the entries of the pair.** The map sending a pair
`(M, t)` to its variable vector `slackVars M t : SlackVar V O → ℝ` is a bijection. -/
theorem slackVars_bijective {V O : Type*} :
    Function.Bijective (fun p : (V → O → ℝ) × (V → V → O → ℝ) => slackVars p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · intro p q h
    obtain ⟨M, t⟩ := p
    obtain ⟨M', t'⟩ := q
    have hM : M = M' := by
      funext x a
      exact congrFun h (.inl (x, a))
    have ht : t = t' := by
      funext x y a
      exact congrFun h (.inr (x, y, a))
    rw [hM, ht]
  · intro f
    refine ⟨⟨fun x a => f (.inl (x, a)), fun x y a => f (.inr (x, y, a))⟩, ?_⟩
    funext v
    cases v with
    | inl p =>
      obtain ⟨x, a⟩ := p
      rfl
    | inr p =>
      obtain ⟨x, y, a⟩ := p
      rfl

/-- **Number of variables of the slack system.** The variable family `SlackVar V O` has
`|V| * |A| + |V| ^ 2 * |A|` elements, where `|A|` is the number of outcomes. -/
theorem card_slackVar {V O : Type*} [Fintype V] [Fintype O] :
    Fintype.card (SlackVar V O) =
      Fintype.card V * Fintype.card O + Fintype.card V * Fintype.card V * Fintype.card O := by
  unfold SlackVar
  simp only [Fintype.card_sum, Fintype.card_prod]
  ring

/-- **Number of constraints of the slack system.** The constraint family `SlackCon V O` has
`|V| * |A| + |V| + 2 * |V| ^ 2 * |A| + |V| ^ 2` elements, where `|A|` is the number of
outcomes. -/
theorem card_slackCon {V O : Type*} [Fintype V] [Fintype O] :
    Fintype.card (SlackCon V O) =
      Fintype.card V * Fintype.card O + Fintype.card V +
        2 * (Fintype.card V * Fintype.card V * Fintype.card O) +
        Fintype.card V * Fintype.card V := by
  unfold SlackCon
  simp only [Fintype.card_sum, Fintype.card_prod]
  ring

/-! ### Projection, lifts and optimal values -/

/-- **Individual fairness as a linear system with slack variables.** A classifier
`M : V → O → ℝ` on a finite outcome set is individually fair with respect to a task metric `d`
if and only if its entries are nonnegative, each row sums to `1`, and there are slack values
`t x y a` with both sign bounds `M x a - M y a ≤ t x y a` and `M y a - M x a ≤ t x y a` and the
slack sum `∑ a, t x y a ≤ 2 * d x y` for all `x, y, a` (the slack form of Dwork et al.
(2012), Lemma 2.1, used here: the fair classifiers are the projections of the feasible
pairs). -/
theorem isLipschitzFair_iff_exists_slack {V O : Type*} [Fintype O] {d : V → V → ℝ}
    {M : V → O → ℝ} :
    IsLipschitzFair d M ↔ (∀ x a, 0 ≤ M x a) ∧ (∀ x, ∑ a, M x a = 1) ∧
      ∃ t : V → V → O → ℝ, (∀ x y a, M x a - M y a ≤ t x y a) ∧
        (∀ x y a, M y a - M x a ≤ t x y a) ∧ ∀ x y, ∑ a, t x y a ≤ 2 * d x y := by
  constructor
  · intro hM
    obtain ⟨hD, htv⟩ := hM
    have hD' : ∀ x, (∀ a, 0 ≤ M x a) ∧ ∑ a, M x a = 1 := hD
    refine ⟨fun x a => (hD' x).1 a, fun x => (hD' x).2, ?_⟩
    refine ⟨fun x y a => |M x a - M y a|, ?_, ?_, ?_⟩
    · intro x y a
      change M x a - M y a ≤ |M x a - M y a|
      exact le_abs_self _
    · intro x y a
      change M y a - M x a ≤ |M x a - M y a|
      have h := neg_le_abs (M x a - M y a)
      linarith
    · intro x y
      change ∑ a, |M x a - M y a| ≤ 2 * d x y
      have htv' : (1 / 2 : ℝ) * ∑ a, |M x a - M y a| ≤ d x y := htv x y
      linarith
  · rintro ⟨h1, h2, t, h3, h4, h5⟩
    refine ⟨fun x => ⟨h1 x, h2 x⟩, ?_⟩
    intro x y
    change (1 / 2 : ℝ) * ∑ a, |M x a - M y a| ≤ d x y
    have habs : ∀ a, |M x a - M y a| ≤ t x y a := by
      intro a
      rw [abs_le]
      constructor
      · linarith [h4 x y a]
      · exact h3 x y a
    have hsum : ∑ a, |M x a - M y a| ≤ ∑ a, t x y a :=
      Finset.sum_le_sum (fun a _ => habs a)
    linarith [hsum, h5 x y]

/-- **Feasible pairs project to fair classifiers.** If `(M, t)` is a feasible pair of the slack
system for the task metric `d`, then `M` is individually fair with respect to `d`. -/
theorem isLipschitzFair_of_isSlackFeasible {V O : Type*} [Fintype O] {d : V → V → ℝ}
    {M : V → O → ℝ} {t : V → V → O → ℝ} (h : IsSlackFeasible d M t) : IsLipschitzFair d M := by
  rw [isSlackFeasible_iff] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [isLipschitzFair_iff_exists_slack]
  exact ⟨h1, h2, t, h3, h4, h5⟩

/-- **Fair classifiers lift to feasible pairs.** If a classifier `M` on a finite outcome set is
individually fair with respect to a task metric `d`, then `M` with the slack values
`t x y a = |M x a - M y a|` is a feasible pair of the slack system for `d`. -/
theorem isSlackFeasible_abs {V O : Type*} [Fintype O] {d : V → V → ℝ} {M : V → O → ℝ}
    (hM : IsLipschitzFair d M) : IsSlackFeasible d M (fun x y a => |M x a - M y a|) := by
  rw [isSlackFeasible_iff]
  obtain ⟨hD, htv⟩ := hM
  have hD' : ∀ x, (∀ a, 0 ≤ M x a) ∧ ∑ a, M x a = 1 := hD
  refine ⟨fun x a => (hD' x).1 a, fun x => (hD' x).2, ?_, ?_, ?_⟩
  · intro x y a
    show M x a - M y a ≤ |M x a - M y a|
    exact le_abs_self _
  · intro x y a
    show M y a - M x a ≤ |M x a - M y a|
    have h := neg_le_abs (M x a - M y a)
    linarith
  · intro x y
    show ∑ a, |M x a - M y a| ≤ 2 * d x y
    have htv' : (1 / 2 : ℝ) * ∑ a, |M x a - M y a| ≤ d x y := htv x y
    linarith

/-- **The fairness optimum is the optimal value of the slack system.** For a task metric `d`
and a loss `L` on finite sets, `fairnessOpt d L` is the infimum of `expectedLoss L M` over the
feasible pairs `(M, t)` of the slack system for `d` (Dwork et al. (2012), Lemma 2.1). When there
is no feasible pair both sides are the totalization `0`. -/
theorem fairnessOpt_eq_iInf_slack {V O : Type*} [Fintype V] [Fintype O] (d : V → V → ℝ)
    (L : V → O → ℝ) :
    fairnessOpt d L = ⨅ p : {p : (V → O → ℝ) × (V → V → O → ℝ) // IsSlackFeasible d p.1 p.2},
      expectedLoss L p.1.1 := by
  have hrange : Set.range (fun p : {p : (V → O → ℝ) × (V → V → O → ℝ) //
      IsSlackFeasible d p.1 p.2} => expectedLoss L p.1.1) =
      Set.range (fun M : {M : V → O → ℝ // IsLipschitzFair d M} =>
        expectedLoss L (M : V → O → ℝ)) := by
    apply Set.Subset.antisymm
    · rintro y ⟨⟨⟨M, t⟩, h⟩, rfl⟩
      exact ⟨⟨M, isLipschitzFair_of_isSlackFeasible h⟩, rfl⟩
    · rintro y ⟨⟨M, hM⟩, rfl⟩
      exact ⟨⟨⟨M, fun x y a => |M x a - M y a|⟩, isSlackFeasible_abs hM⟩, rfl⟩
  unfold fairnessOpt
  change sInf _ = sInf _
  exact congrArg sInf hrange.symm

/-- **Optimal feasible pairs give optimal fair classifiers.** Let `(M, t)` be a feasible pair of
the slack system for a task metric `d` whose expected loss `expectedLoss L M` is at most that of
every feasible pair. Then `M` is individually fair with respect to `d` and attains the fairness
optimum: `expectedLoss L M = fairnessOpt d L`. -/
theorem expectedLoss_eq_fairnessOpt_of_isSlackFeasible {V O : Type*} [Fintype V] [Fintype O]
    {d : V → V → ℝ} {L : V → O → ℝ} {M : V → O → ℝ} {t : V → V → O → ℝ}
    (h : IsSlackFeasible d M t)
    (hopt : ∀ M' t', IsSlackFeasible d M' t' → expectedLoss L M ≤ expectedLoss L M') :
    IsLipschitzFair d M ∧ expectedLoss L M = fairnessOpt d L := by
  have : Nonempty {p : (V → O → ℝ) × (V → V → O → ℝ) // IsSlackFeasible d p.1 p.2} :=
    ⟨⟨⟨M, t⟩, h⟩⟩
  have hfair : IsLipschitzFair d M := isLipschitzFair_of_isSlackFeasible h
  refine ⟨hfair, ?_⟩
  rw [fairnessOpt_eq_iInf_slack]
  apply le_antisymm
  · apply le_ciInf
    rintro ⟨⟨M', t'⟩, h'⟩
    exact hopt M' t' h'
  · have hbdd : BddBelow (Set.range fun p : {p : (V → O → ℝ) × (V → V → O → ℝ) //
        IsSlackFeasible d p.1 p.2} => expectedLoss L p.1.1) := by
      refine ⟨expectedLoss L M, ?_⟩
      rintro y ⟨⟨⟨M', t'⟩, h'⟩, rfl⟩
      exact hopt M' t' h'
    exact ciInf_le hbdd ⟨⟨M, t⟩, h⟩

/-- **Optimal fair classifiers lift to optimal feasible pairs.** Let `M` be a classifier that is
individually fair with respect to a task metric `d` and attains the fairness optimum,
`expectedLoss L M = fairnessOpt d L`. Then `M` with the slack values `|M x a - M y a|` is a
feasible pair of the slack system for `d`, and its expected loss is at most that of every
feasible pair. -/
theorem isSlackFeasible_abs_and_le_of_expectedLoss_eq_fairnessOpt {V O : Type*} [Fintype V]
    [Fintype O] {d : V → V → ℝ} {L : V → O → ℝ} {M : V → O → ℝ} (hM : IsLipschitzFair d M)
    (hopt : expectedLoss L M = fairnessOpt d L) :
    IsSlackFeasible d M (fun x y a => |M x a - M y a|) ∧
      ∀ M' t', IsSlackFeasible d M' t' → expectedLoss L M ≤ expectedLoss L M' := by
  have hfeas : IsSlackFeasible d M (fun x y a => |M x a - M y a|) := isSlackFeasible_abs hM
  refine ⟨hfeas, ?_⟩
  intro M' t' h'
  rw [hopt, fairnessOpt_eq_iInf_slack]
  have hbdd : BddBelow (Set.range fun p : {p : (V → O → ℝ) × (V → V → O → ℝ) //
      IsSlackFeasible d p.1 p.2} => expectedLoss L p.1.1) := by
    have hbound : ∀ N : V → O → ℝ, (∀ x a, 0 ≤ N x a) → (∀ x, ∑ a, N x a = 1) →
        (Fintype.card V : ℝ)⁻¹ * (∑ x, ∑ a, -|L x a|) ≤ expectedLoss L N := by
      intro N hN1 hN2
      unfold expectedLoss
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro a _
      have h1 : N x a * (-|L x a|) ≤ N x a * L x a :=
        mul_le_mul_of_nonneg_left (neg_abs_le (L x a)) (hN1 x a)
      have h2 : N x a ≤ 1 := by
        have h := Finset.single_le_sum (fun b _ => hN1 x b) (Finset.mem_univ a)
        rw [hN2 x] at h
        exact h
      have h3 : N x a * |L x a| ≤ 1 * |L x a| :=
        mul_le_mul_of_nonneg_right h2 (abs_nonneg (L x a))
      linarith
    refine ⟨(Fintype.card V : ℝ)⁻¹ * (∑ x, ∑ a, -|L x a|), ?_⟩
    rintro y ⟨⟨⟨N, s⟩, hNs⟩, rfl⟩
    rw [isSlackFeasible_iff] at hNs
    obtain ⟨h1, h2, -, -, -⟩ := hNs
    exact hbound N h1 h2
  exact ciInf_le hbdd ⟨⟨M', t'⟩, h'⟩

end

end

end Cslib.MachineLearning.IndividualFairness
