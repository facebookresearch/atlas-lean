/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.StoSOO
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.HoeffdingBounded

/-!
# Concentration of the estimates of StoSOO

The rewards of StoSOO (`StoSOO.IsRun`) come here from reward stacks on a probability space `Ω`:
`Z x u ω ∈ [0, 1]` is the reward of the evaluation number `u + 1` at the point `x`. Rewards
`y ω : ℕ → [0, 1]` read the stacks (`StoSOO.ReadsStacks`) when, along the run of StoSOO with the
rewards `y ω`, each of the first `n` evaluations, at a point `x` with `c` earlier evaluations at
`x`, gets the reward `Z x c ω`. Let `P_H` be the finite set of the centers of the nodes of depth at
most `H`, let the first `k` rewards `Z x u`, `u < k`, at the points `x` of `P_H` be measurable,
independent and of mean `f x`, let `δ > 0`, and for every `ω` let the rewards `y ω` read the stacks.
Then the set of the `ω` such that the estimates of StoSOO with the rewards `y ω` are accurate
(`StoSOO.Accurate`) after every step that has made at most `n` evaluations, that is, such that at
every evaluated point the average of the rewards is within the width of its count of `f`, is
measurable and has probability at least `1 - 2δ`; its measurability needs only the measurability
of these rewards and that the rewards `y ω` read the stacks.

## Main definitions

* `StoSOO.stackBValue`: the b-values for rewards read from stacks. With them, the steps of
  StoSOO are a function of the stacks: the run on the stacks.
* `StoSOO.EvaluatedBy`: a point is evaluated within the first `n` evaluations of the run on the
  stacks.
* `StoSOO.ReadsStacks`: rewards that read stacks along their own run. `StoSOO.stackRewards`
  gives rewards that read given stacks.

## Main statements

* `StoSOO.measureReal_accurate_ge`: the concentration of the estimates of StoSOO.
* `StoSOO.measurableSet_accurate`: for measurable rewards and rewards `y ω` that read the stacks,
  the event of the concentration is measurable.
* `StoSOO.state_eq_stack_of_readsStacks`: up to its evaluation `n`, the run of StoSOO with rewards
  that read stacks is the run on the stacks.
* `StoSOO.evaluatedBy_iff_of_eqOn`: whether a point is evaluated does not depend on its stack.
* `StoSOO.measurable_stackState`: the run on the stacks is measurable in the stacks.

## Implementation notes

The proof needs no conditional laws. Whether a point `x` is evaluated depends only on the first `k`
rewards at the other points of `P_H` (`StoSOO.evaluatedBy_iff_of_eqOn`), so it is independent of the
first `k` rewards at `x`, the only ones the run reads there; Hoeffding's inequality bounds each
average of these rewards, and at most `n` points are evaluated.

## References

* M. Valko, A. Carpentier and R. Munos, *Stochastic simultaneous optimistic optimization*,
  Proceedings of the 30th International Conference on Machine Learning (ICML 2013), PMLR 28(2),
  19–27, Lemma 1 and its proof (p. 22).
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, version hal-00747575v5 (2014), Section 4.2.1 (p. 78), with the
  event (3.10) (p. 46) and the b-values (4.3) (p. 78).
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58(301) (1963), 13–30.
-/

@[expose] public section

open Finset unitInterval

namespace Cslib.MachineLearning.OptimisticOptimization

namespace StoSOO

variable {X : Type*} {K : ℕ}

/-! ### StoSOO on reward stacks -/

/- The b-value of the node `a` when the rewards come from the stacks `z`: the evaluation number
`c + 1` at the point `x` gets the reward `z x c`. It is `+∞` when the center of `a` has not been
evaluated, and otherwise the average of the first `c` rewards of the stack at the center, with `c`
the count there, plus the width of `c`. -/
noncomputable def stackBValue (P : HierarchicalPartition X K) (k n : ℕ) (δ : ℝ) (z : X → ℕ → I)
    (ev : List (Node K)) (a : Node K) : EReal :=
  if count P ev (point P a) = 0 then ⊤
  else (((∑ u ∈ range (count P ev (point P a)), (z (point P a) u : ℝ)) /
    count P ev (point P a) + width k n δ (count P ev (point P a)) : ℝ) : EReal)

/- The point `x` is evaluated within the first `n` evaluations of StoSOO run on the reward stacks
`z`. -/
def EvaluatedBy (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ) (τ : TieRule K)
    (z : X → ℕ → I) (x : X) : Prop :=
  ∃ j, (state P k H τ (stackBValue P k n δ z) j).evals.length ≤ n ∧
    ∃ a ∈ (state P k H τ (stackBValue P k n δ z) j).evals, point P a = x

/- A point evaluated by the run on the stacks belongs to `P_H`. -/
theorem mem_centersUpTo_of_evaluatedBy {P : HierarchicalPartition X K} {k H n : ℕ} {δ : ℝ}
    {τ : TieRule K} {z : X → ℕ → I} {x : X} (h : EvaluatedBy P k H n δ τ z x) :
    x ∈ centersUpTo P H := by
  obtain ⟨j, -, a, ha, rfl⟩ := h
  exact point_mem_centersUpTo (fst_le_of_mem_evals P k H τ _ j a ha)

open Classical in
/- At most `n` points are evaluated within the first `n` evaluations. -/
theorem card_filter_evaluatedBy_le (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ)
    (τ : TieRule K) (z : X → ℕ → I) (S : Finset X) :
    (S.filter fun x ↦ EvaluatedBy P k H n δ τ z x).card ≤ n := by
  set F := S.filter fun x ↦ EvaluatedBy P k H n δ τ z x
  rcases F.eq_empty_or_nonempty with hF | hF
  · rw [hF, card_empty]
    exact Nat.zero_le _
  let jx : X → ℕ := fun x ↦ if h : EvaluatedBy P k H n δ τ z x then h.choose else 0
  have hjx : ∀ x ∈ F, (state P k H τ (stackBValue P k n δ z) (jx x)).evals.length ≤ n ∧
      ∃ a ∈ (state P k H τ (stackBValue P k n δ z) (jx x)).evals, point P a = x := by
    intro x hx
    have h := (mem_filter.1 hx).2
    simp only [jx, h, ↓reduceDIte]
    exact h.choose_spec
  obtain ⟨x₀, hx₀, he⟩ := exists_mem_eq_sup' hF jx
  set ev := (state P k H τ (stackBValue P k n δ z) (F.sup' hF jx)).evals
  have hsub : F ⊆ ev.toFinset.image (point P) := by
    intro x hx
    obtain ⟨-, a, ha, hax⟩ := hjx x hx
    refine mem_image.2 ⟨a, List.mem_toFinset.2 ?_, hax⟩
    exact (evals_prefix_state P k H τ _ (le_sup' jx hx)).subset ha
  calc F.card ≤ (ev.toFinset.image (point P)).card := card_le_card hsub
    _ ≤ ev.toFinset.card := card_image_le
    _ ≤ ev.length := List.toFinset_card_le ev
    _ ≤ n := by rw [show ev = _ from congrArg (fun j ↦ (state P k H τ _ j).evals) he]
                exact (hjx x₀ hx₀).1

/-! ### The run on the stacks of the other points -/

/- The b-value of a node on the stacks depends only on the first `T` rewards of the stack at its
center, where `T` is the count there. -/
theorem stackBValue_congr {P : HierarchicalPartition X K} {k n : ℕ} {δ : ℝ} {z z' : X → ℕ → I}
    {ev : List (Node K)} {a : Node K}
    (h : ∀ u < count P ev (point P a), z (point P a) u = z' (point P a) u) :
    stackBValue P k n δ z ev a = stackBValue P k n δ z' ev a := by
  unfold stackBValue
  split_ifs
  · rfl
  · rw [sum_congr rfl fun u hu ↦ by rw [h u (mem_range.1 hu)]]

/- Let the stacks `z` and `z'` agree at the points of `P_H` other than `x`, on their first `k`
rewards. From a state of the run on `z` in which `x` has not been evaluated, a step on `z` and a
step on `z'` are the same. -/
theorem step_stack_eq_of_eqOn (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ)
    (τ : TieRule K) {z z' : X → ℕ → I} {x : X}
    (hz : ∀ y ∈ centersUpTo P H, y ≠ x → ∀ u < k, z y u = z' y u) (j : ℕ)
    (hx : ∀ a ∈ (state P k H τ (stackBValue P k n δ z) j).evals, point P a ≠ x) :
    step P k H τ (stackBValue P k n δ z) (state P k H τ (stackBValue P k n δ z) j) =
      step P k H τ (stackBValue P k n δ z') (state P k H τ (stackBValue P k n δ z) j) := by
  refine step_congr P k H τ _ fun hlt a ha ↦ stackBValue_congr fun u hu ↦ ?_
  have hpa : point P a ≠ x := by
    rintro rfl
    rw [count_eq_zero_of_forall P hx] at hu
    exact Nat.not_lt_zero _ hu
  have hdepth : a.1 ≤ H := (mem_filter.1 ha).2.1 ▸ hlt.trans (top_le_state P k H τ _ j)
  exact hz _ (point_mem_centersUpTo hdepth) hpa u
    (hu.trans_le (count_le_state P k H τ _ j _))

/- Let the stacks `z` and `z'` agree at the points of `P_H` other than `x`, on their first `k`
rewards. The runs on `z` and on `z'` agree up to every step at which `x` has not been evaluated
in the run on `z`. -/
theorem state_stack_eq_of_eqOn (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ)
    (τ : TieRule K) {z z' : X → ℕ → I} {x : X}
    (hz : ∀ y ∈ centersUpTo P H, y ≠ x → ∀ u < k, z y u = z' y u) :
    ∀ j, (∀ a ∈ (state P k H τ (stackBValue P k n δ z) j).evals, point P a ≠ x) →
      state P k H τ (stackBValue P k n δ z) j = state P k H τ (stackBValue P k n δ z') j
  | 0, _ => rfl
  | j + 1, hx => by
    have hx' : ∀ a ∈ (state P k H τ (stackBValue P k n δ z) j).evals, point P a ≠ x :=
      fun a ha ↦ hx a ((evals_prefix_state P k H τ _ (Nat.le_succ j)).subset ha)
    rw [state_succ, state_succ, step_stack_eq_of_eqOn P k H n δ τ hz j hx',
      state_stack_eq_of_eqOn P k H n δ τ hz j hx']

/- Whether the point `x` is evaluated within the first `n` evaluations of the run on the stacks
does not depend on the stack at `x`, nor on the stacks outside `P_H`, nor on the rewards past the
first `k` of each stack. -/
theorem evaluatedBy_iff_of_eqOn (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ)
    (τ : TieRule K) {z z' : X → ℕ → I} {x : X}
    (hz : ∀ y ∈ centersUpTo P H, y ≠ x → ∀ u < k, z y u = z' y u) :
    EvaluatedBy P k H n δ τ z x ↔ EvaluatedBy P k H n δ τ z' x := by
  have key : ∀ {z z' : X → ℕ → I}, (∀ y ∈ centersUpTo P H, y ≠ x → ∀ u < k, z y u = z' y u) →
      EvaluatedBy P k H n δ τ z x → EvaluatedBy P k H n δ τ z' x := by
    intro z z' hz ⟨j, hlen, hex⟩
    classical
    have hex' : ∃ j, ∃ a ∈ (state P k H τ (stackBValue P k n δ z) j).evals, point P a = x :=
      ⟨j, hex⟩
    have hle : Nat.find hex' ≤ j := Nat.find_min' hex' hex
    obtain ⟨i, hi⟩ : ∃ i, Nat.find hex' = i + 1 := by
      refine Nat.exists_eq_add_one_of_ne_zero fun h0 ↦ ?_
      have := Nat.find_spec hex'
      rw [h0] at this
      simp [state, init] at this
    have hnot : ∀ a ∈ (state P k H τ (stackBValue P k n δ z) i).evals, point P a ≠ x := by
      intro a ha hax
      exact Nat.find_min hex' (by omega) ⟨a, ha, hax⟩
    have heq : state P k H τ (stackBValue P k n δ z) (i + 1) =
        state P k H τ (stackBValue P k n δ z') (i + 1) := by
      rw [state_succ, state_succ, step_stack_eq_of_eqOn P k H n δ τ hz i hnot,
        state_stack_eq_of_eqOn P k H n δ τ hz i hnot]
    refine ⟨i + 1, ?_, ?_⟩
    · rw [← heq]
      exact ((evals_prefix_state P k H τ _ (hi ▸ hle)).length_le).trans hlen
    · rw [← heq, ← hi]
      exact Nat.find_spec hex'
  exact ⟨key hz, key fun y hy hyx u hu ↦ (hz y hy hyx u hu).symm⟩

/-! ### Rewards read from the stacks -/

/- Summing `g` of the number of earlier evaluations at `x` over the evaluations at `x` gives the sum
of `g u` over the `u` less than the count at `x`. -/
theorem sum_evalsAt_count_take (P : HierarchicalPartition X K) (x : X) :
    ∀ (ev : List (Node K)) (g : ℕ → ℝ),
      ∑ i ∈ evalsAt P ev x, g (count P (ev.take i) x) = ∑ u ∈ range (count P ev x), g u
  | [], g => by simp [evalsAt, count_nil]
  | a :: ev, g => by
    classical
    have ih := sum_evalsAt_count_take P x ev fun u ↦ g ((if point P a = x then 1 else 0) + u)
    rw [evalsAt, sum_filter] at ih ⊢
    simp only [Fin.getElem_fin] at ih
    change (∑ i : Fin (ev.length + 1), if point P (a :: ev)[i] = x then
      g (count P ((a :: ev).take i) x) else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, List.take_zero, List.take_succ_cons, count_nil,
      count_cons]
    rw [ih]
    by_cases hx : point P a = x
    · simp only [hx, ↓reduceIte]
      rw [Nat.add_comm 1, sum_range_succ', add_comm (g 0)]
      simp only [Nat.add_comm 1]
    · simp [hx]

/- The rewards `y` read the stacks `z`: along the run of StoSOO with the rewards `y`, each of the
first `n` evaluations, say at the point `x` with `c` earlier evaluations at `x`, gets the reward
`z x c`. -/
def ReadsStacks (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ) (τ : TieRule K)
    (z : X → ℕ → I) (y : ℕ → I) : Prop :=
  ∀ j i (hi : i < (state P k H τ (bValue P k n δ y) j).evals.length), i < n →
    y i = z (point P (state P k H τ (bValue P k n δ y) j).evals[i])
      (count P ((state P k H τ (bValue P k n δ y) j).evals.take i)
        (point P (state P k H τ (bValue P k n δ y) j).evals[i]))

/- If every evaluation of the list `ev`, at a point `x` with `c` earlier evaluations at `x`, has
the reward `z x c`, then the sum of the rewards at a point `x` is the sum of the first `T` rewards
of the stack at `x`, where `T` is the count there. -/
theorem sum_evalsAt_eq_of_reads (P : HierarchicalPartition X K) {z : X → ℕ → I} {y : ℕ → I}
    {ev : List (Node K)}
    (h : ∀ i (hi : i < ev.length), y i = z (point P ev[i]) (count P (ev.take i) (point P ev[i])))
    (x : X) : ∑ i ∈ evalsAt P ev x, (y i : ℝ) = ∑ u ∈ range (count P ev x), (z x u : ℝ) := by
  classical
  rw [← sum_evalsAt_count_take P x ev fun u ↦ (z x u : ℝ)]
  refine sum_congr rfl fun i hi ↦ ?_
  have hix : point P ev[(i : ℕ)] = x := (mem_filter.1 hi).2
  rw [h i i.2, hix]

/- If every evaluation of the list `ev`, at a point `x` with `c` earlier evaluations at `x`, has
the reward `z x c`, then the b-values after `ev` are the b-values on the stacks `z`. -/
theorem bValue_eq_stackBValue_of_reads (P : HierarchicalPartition X K) (k n : ℕ) (δ : ℝ)
    {z : X → ℕ → I} {y : ℕ → I} {ev : List (Node K)}
    (h : ∀ i (hi : i < ev.length), y i = z (point P ev[i]) (count P (ev.take i) (point P ev[i])))
    (a : Node K) : bValue P k n δ y ev a = stackBValue P k n δ z ev a := by
  by_cases hc : count P ev (point P a) = 0
  · rw [bValue_of_count_eq_zero hc]
    simp only [stackBValue, hc, ↓reduceIte]
  · rw [bValue_eq_of_count_ne_zero hc, mean, sum_evalsAt_eq_of_reads P h]
    simp only [stackBValue, hc, ↓reduceIte]

/- Up to its evaluation number `n`, the run of StoSOO with rewards that read the stacks is the run
on the stacks. -/
theorem state_eq_stack_of_readsStacks (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ)
    (τ : TieRule K) {z : X → ℕ → I} {y : ℕ → I} (hy : ReadsStacks P k H n δ τ z y) :
    ∀ j, (state P k H τ (bValue P k n δ y) j).evals.length ≤ n →
      state P k H τ (bValue P k n δ y) j = state P k H τ (stackBValue P k n δ z) j
  | 0, _ => rfl
  | j + 1, hlen => by
    have hlen' : (state P k H τ (bValue P k n δ y) j).evals.length ≤ n :=
      ((evals_prefix_state P k H τ _ (Nat.le_succ j)).length_le).trans hlen
    have ih := state_eq_stack_of_readsStacks P k H n δ τ hy j hlen'
    rw [state_succ, state_succ, ← ih]
    refine congrArg Prod.fst (step_congr P k H τ _ fun _ a _ ↦ ?_)
    exact bValue_eq_stackBValue_of_reads P k n δ
      (fun i hi ↦ hy j i hi (hi.trans_le hlen')) a

/- Let the rewards `y` read the stacks `z`. At every step at which the run on the stacks has made
at most `n` evaluations, the run of StoSOO with the rewards `y` is the run on the stacks. -/
theorem state_eq_stack_of_readsStacks' (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ)
    (τ : TieRule K) {z : X → ℕ → I} {y : ℕ → I} (hy : ReadsStacks P k H n δ τ z y) :
    ∀ j, (state P k H τ (stackBValue P k n δ z) j).evals.length ≤ n →
      state P k H τ (bValue P k n δ y) j = state P k H τ (stackBValue P k n δ z) j
  | 0, _ => rfl
  | j + 1, hlen => by
    have hlen' : (state P k H τ (stackBValue P k n δ z) j).evals.length ≤ n :=
      ((evals_prefix_state P k H τ _ (Nat.le_succ j)).length_le).trans hlen
    have ih := state_eq_stack_of_readsStacks' P k H n δ τ hy j hlen'
    have hlen'' : (state P k H τ (bValue P k n δ y) j).evals.length ≤ n := ih ▸ hlen'
    rw [state_succ, state_succ, ← ih]
    refine congrArg Prod.fst (step_congr P k H τ _ fun _ a _ ↦ ?_)
    exact bValue_eq_stackBValue_of_reads P k n δ
      (fun i hi ↦ hy j i hi (hi.trans_le hlen'')) a

/- If the stacks `z` and `z'` agree at the points of `P_H` on their first `k` rewards, the runs on
`z` and on `z'` are the same. -/
theorem state_stack_eq_of_eqOn_centersUpTo (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ)
    (τ : TieRule K) {z z' : X → ℕ → I} (hz : ∀ y ∈ centersUpTo P H, ∀ u < k, z y u = z' y u) :
    ∀ j, state P k H τ (stackBValue P k n δ z) j = state P k H τ (stackBValue P k n δ z') j
  | 0 => rfl
  | j + 1 => by
    rw [state_succ, state_succ, ← state_stack_eq_of_eqOn_centersUpTo P k H n δ τ hz j]
    refine congrArg Prod.fst (step_congr P k H τ _ fun hlt a ha ↦ stackBValue_congr fun u hu ↦ ?_)
    have hdepth : a.1 ≤ H := (mem_filter.1 ha).2.1 ▸ hlt.trans (top_le_state P k H τ _ j)
    exact hz _ (point_mem_centersUpTo hdepth) u (hu.trans_le (count_le_state P k H τ _ j _))

open Classical in
/- The rewards read from the stacks `z` along the run on the stacks: the evaluation number `i + 1`
of that run, at a point `x` with `c` earlier evaluations at `x`, gets the reward `z x c`. The
reward is `0` past the evaluations that the run makes. -/
noncomputable def stackRewards (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ)
    (τ : TieRule K) (z : X → ℕ → I) (i : ℕ) : I :=
  if h : ∃ j, i < (state P k H τ (stackBValue P k n δ z) j).evals.length then
    z (point P ((state P k H τ (stackBValue P k n δ z) (Nat.find h)).evals[i]'(Nat.find_spec h)))
      (count P ((state P k H τ (stackBValue P k n δ z) (Nat.find h)).evals.take i)
        (point P ((state P k H τ (stackBValue P k n δ z) (Nat.find h)).evals[i]'
          (Nat.find_spec h))))
  else 0

/- The reward that the rewards read from the stacks give to the evaluation number `i + 1` of the
run on the stacks, at a point `x` with `c` earlier evaluations at `x`, is `z x c`. -/
theorem stackRewards_eq (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ) (τ : TieRule K)
    (z : X → ℕ → I) (j i : ℕ) (hi : i < (state P k H τ (stackBValue P k n δ z) j).evals.length) :
    stackRewards P k H n δ τ z i = z (point P (state P k H τ (stackBValue P k n δ z) j).evals[i])
      (count P ((state P k H τ (stackBValue P k n δ z) j).evals.take i)
        (point P (state P k H τ (stackBValue P k n δ z) j).evals[i])) := by
  classical
  have h : ∃ j, i < (state P k H τ (stackBValue P k n δ z) j).evals.length := ⟨j, hi⟩
  have hpre := evals_prefix_state P k H τ (stackBValue P k n δ z) (Nat.find_min' h hi)
  have hget : (state P k H τ (stackBValue P k n δ z) (Nat.find h)).evals[i]'(Nat.find_spec h) =
      (state P k H τ (stackBValue P k n δ z) j).evals[i] := hpre.getElem (Nat.find_spec h)
  have htake : (state P k H τ (stackBValue P k n δ z) (Nat.find h)).evals.take i =
      (state P k H τ (stackBValue P k n δ z) j).evals.take i :=
    (List.prefix_iff_eq_take.1 ((List.take_prefix i _).trans hpre)).trans (by
      rw [List.length_take, min_eq_left (Nat.find_spec h).le])
  simp only [stackRewards, h, ↓reduceDIte, hget, htake]

/- The run of StoSOO with the rewards read from the stacks is the run on the stacks, at every
step. -/
theorem state_stackRewards (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ) (τ : TieRule K)
    (z : X → ℕ → I) : ∀ j, state P k H τ (bValue P k n δ (stackRewards P k H n δ τ z)) j =
      state P k H τ (stackBValue P k n δ z) j
  | 0 => rfl
  | j + 1 => by
    rw [state_succ, state_succ, state_stackRewards P k H n δ τ z j]
    refine congrArg Prod.fst (step_congr P k H τ _ fun _ a _ ↦ ?_)
    exact bValue_eq_stackBValue_of_reads P k n δ
      (fun i hi ↦ stackRewards_eq P k H n δ τ z j i hi) a

/- The rewards read from given stacks read them. -/
theorem readsStacks_stackRewards (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ)
    (τ : TieRule K) (z : X → ℕ → I) :
    ReadsStacks P k H n δ τ z (stackRewards P k H n δ τ z) := by
  intro j i hi _
  simp only [state_stackRewards] at hi ⊢
  exact stackRewards_eq P k H n δ τ z j i hi

/-! ### Measurability of the run on the stacks -/

section Measurability

open MeasureTheory

/- The b-value of a node on the stacks, for fixed evaluations, is measurable in the stacks. -/
theorem measurable_stackBValue (P : HierarchicalPartition X K) (k n : ℕ) (δ : ℝ)
    (ev : List (Node K)) (a : Node K) :
    Measurable fun z : X → ℕ → I ↦ stackBValue P k n δ z ev a := by
  unfold stackBValue
  split_ifs
  · exact measurable_const
  · refine measurable_coe_real_ereal.comp ((Measurable.div_const ?_ _).add_const _)
    exact Finset.measurable_sum _ fun u _ ↦
      measurable_subtype_coe.comp ((measurable_pi_apply u).comp (measurable_pi_apply _))

/- The node that a rule to break ties chooses, among those of a finite set where measurable
values are largest, depends measurably on the values. -/
theorem TieRule.measurableSet_argmax_eq {Ω' : Type*} [MeasurableSpace Ω'] (τ : TieRule K)
    (S : Finset (Node K)) {v : Ω' → Node K → EReal} (hv : ∀ a, Measurable fun w ↦ v w a)
    (a₀ : Node K) : MeasurableSet {w | τ.argmax S (v w) = a₀} := by
  classical
  by_cases hS : S.Nonempty
  · have key : ∀ w, τ.argmax S (v w) = τ.choose (S.filter fun a ↦ ∀ b ∈ S, v w b ≤ v w a) := by
      intro w
      simp only [TieRule.argmax, hS, ↓reduceDIte]
      congr 1
      refine filter_congr fun a ha ↦ ⟨fun h b hb ↦ h ▸ le_sup' (v w) hb, fun h ↦ ?_⟩
      exact le_antisymm (le_sup' (v w) ha) (sup'_le hS (v w) h)
    have hset : {w | τ.argmax S (v w) = a₀} = ⋃ F ∈ (S.powerset.filter fun F ↦ τ.choose F = a₀),
        {w | (S.filter fun a ↦ ∀ b ∈ S, v w b ≤ v w a) = F} := by
      ext w
      simp only [Set.mem_ofPred_eq, key, Set.mem_iUnion, mem_filter, mem_powerset, exists_prop]
      exact ⟨fun h ↦ ⟨_, ⟨filter_subset _ _, h⟩, rfl⟩, fun ⟨F, ⟨_, hF⟩, he⟩ ↦ he ▸ hF⟩
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun F _ ↦ ?_
    have hset' : {w | (S.filter fun a ↦ ∀ b ∈ S, v w b ≤ v w a) = F} =
        ⋂ a, {w | (a ∈ S ∧ ∀ b ∈ S, v w b ≤ v w a) ↔ a ∈ F} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, mem_filter]
    rw [hset']
    refine MeasurableSet.iInter fun a ↦ ?_
    have hm : MeasurableSet {w | a ∈ S ∧ ∀ b ∈ S, v w b ≤ v w a} := by
      by_cases ha : a ∈ S
      · have : {w | a ∈ S ∧ ∀ b ∈ S, v w b ≤ v w a} = ⋂ b ∈ S, {w | v w b ≤ v w a} := by
          ext w
          simp [ha]
        rw [this]
        exact Finset.measurableSet_biInter _ fun b _ ↦ measurableSet_le (hv b) (hv a)
      · simp only [ha, false_and, Set.ofPred_false, MeasurableSet.empty]
    by_cases haF : a ∈ F
    · simpa only [haF, iff_true] using hm
    · have : {w | (a ∈ S ∧ ∀ b ∈ S, v w b ≤ v w a) ↔ a ∈ F} =
          {w | a ∈ S ∧ ∀ b ∈ S, v w b ≤ v w a}ᶜ := by
        ext w
        simp [haF]
      rw [this]
      exact hm.compl
  · simp only [TieRule.argmax, hS, ↓reduceDIte]
    exact MeasurableSet.const _

/- In a nonempty finite set, the value at the node that a rule chooses is the largest value. -/
theorem TieRule.apply_argmax_eq_sup' (τ : TieRule K) {β : Type*} [LinearOrder β]
    {S : Finset (Node K)} (hS : S.Nonempty) (v : Node K → β) : v (τ.argmax S v) = S.sup' hS v :=
  le_antisymm (le_sup' v (τ.argmax_mem hS v)) (sup'_le hS v fun _ ha ↦ τ.le_argmax v ha)

/- The discrete part of a state: everything but `v_max`. -/
def Disc (K : ℕ) : Type := Finset (Node K) × ℕ × ℕ × List (Node K)

instance : Countable (Disc K) :=
  inferInstanceAs (Countable (Finset (Node K) × ℕ × ℕ × List (Node K)))

instance : MeasurableSpace (Disc K) := ⊤

instance : MeasurableSingletonClass (Disc K) := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

/- The discrete part of a state. -/
def State.disc (s : State K) : Disc K := (s.tree, s.level, s.top, s.evals)

/- The state with a discrete part and a value of `v_max`. -/
def State.ofDisc (d : Disc K) (v : EReal) : State K := ⟨d.1, d.2.1, d.2.2.1, v, d.2.2.2⟩

/- A state is the state with its discrete part and its value of `v_max`. -/
theorem State.ofDisc_disc (s : State K) : State.ofDisc s.disc s.vmax = s := rfl

/- If a map `A` to the nodes takes each node on a measurable set, then `G ∘ A` is measurable for
every map `G` from the nodes to a countable space with measurable singletons. -/
theorem measurable_of_fibers {Ω' β : Type*} [MeasurableSpace Ω'] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Countable β] {A : Ω' → Node K}
    (hA : ∀ a, MeasurableSet {w | A w = a}) (G : Node K → β) : Measurable fun w ↦ G (A w) := by
  refine measurable_to_countable' fun d ↦ ?_
  have : (fun w ↦ G (A w)) ⁻¹' {d} = ⋃ a ∈ {a | G a = d}, {w | A w = a} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop]
    exact ⟨fun h ↦ ⟨A w, h, rfl⟩, fun ⟨a, ha, he⟩ ↦ he ▸ ha⟩
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun a _ ↦ hA a

/- One step from a state with a fixed discrete part and a measurable value of `v_max` is
measurable in the stacks. -/
theorem measurable_step_stack (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ)
    (τ : TieRule K) (d : Disc K) {v : (X → ℕ → I) → EReal} (hv : Measurable v) :
    Measurable (fun z ↦ (step P k H τ (stackBValue P k n δ z) (State.ofDisc d (v z))).1.disc) ∧
      Measurable fun z ↦ (step P k H τ (stackBValue P k n δ z) (State.ofDisc d (v z))).1.vmax := by
  obtain ⟨T, h, top, ev⟩ := d
  by_cases htop : top < h
  · simp only [step, State.ofDisc, htop, ↓reduceIte]
    exact ⟨measurable_const, measurable_const⟩
  by_cases hne : (leaves T h).Nonempty
  · set A : (X → ℕ → I) → Node K := fun z ↦ τ.argmax (leaves T h) (stackBValue P k n δ z ev)
    have hA : ∀ a, MeasurableSet {z | A z = a} := fun a ↦
      τ.measurableSet_argmax_eq _ (fun b ↦ measurable_stackBValue P k n δ ev b) a
    have hB : Measurable fun z ↦ stackBValue P k n δ z ev (A z) := by
      have : (fun z ↦ stackBValue P k n δ z ev (A z)) =
          fun z ↦ (leaves T h).sup' hne fun a ↦ stackBValue P k n δ z ev a := by
        funext z
        exact τ.apply_argmax_eq_sup' hne _
      rw [this]
      have hs := Finset.measurable_sup' hne (f := fun a z ↦ stackBValue P k n δ z ev a)
        fun a _ ↦ measurable_stackBValue P k n δ ev a
      convert hs using 1
      funext z
      rw [Finset.sup'_apply]
    have hC : MeasurableSet {z | v z ≤ stackBValue P k n δ z ev (A z)} := measurableSet_le hv hB
    constructor
    · have hd : (fun z ↦ (step P k H τ (stackBValue P k n δ z)
          (State.ofDisc (T, h, top, ev) (v z))).1.disc) = fun z ↦
          if v z ≤ stackBValue P k n δ z ev (A z) then
            (fun a ↦ if count P ev (point P a) < k then ((T, h + 1, top, ev ++ [a]) : Disc K)
              else ((T ∪ univ.image a.child, h + 1, top, ev) : Disc K)) (A z)
          else ((T, h + 1, top, ev) : Disc K) := by
        funext z
        by_cases hc : v z ≤ stackBValue P k n δ z ev (A z) <;>
          by_cases hk : count P ev (point P (A z)) < k <;>
          simp only [step, State.ofDisc, State.disc, htop, hne, hc, hk, A, ↓reduceIte] <;> rfl
      rw [hd]
      exact Measurable.ite hC (measurable_of_fibers (β := Disc K) hA fun a ↦
        if count P ev (point P a) < k then ((T, h + 1, top, ev ++ [a]) : Disc K)
        else ((T ∪ univ.image a.child, h + 1, top, ev) : Disc K)) measurable_const
    · have hd : (fun z ↦ (step P k H τ (stackBValue P k n δ z)
          (State.ofDisc (T, h, top, ev) (v z))).1.vmax) = fun z ↦
          max (v z) (stackBValue P k n δ z ev (A z)) := by
        funext z
        by_cases hc : v z ≤ stackBValue P k n δ z ev (A z) <;>
          by_cases hk : count P ev (point P (A z)) < k <;>
          simp only [step, State.ofDisc, htop, hne, hc, hk, A, ↓reduceIte, max_def]
      rw [hd]
      exact hv.max hB
  · simp only [step, State.ofDisc, State.disc, htop, hne, ↓reduceIte]
    exact ⟨measurable_const, hv⟩

/- The state of the run on the stacks after `j` steps is measurable in the stacks: its discrete
part, and `v_max`. -/
theorem measurable_stackState (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ)
    (τ : TieRule K) (j : ℕ) :
    Measurable (fun z ↦ (state P k H τ (stackBValue P k n δ z) j).disc) ∧
      Measurable fun z ↦ (state P k H τ (stackBValue P k n δ z) j).vmax := by
  induction j with
  | zero =>
    simp only [state, init, State.disc]
    exact ⟨measurable_const, measurable_const⟩
  | succ j ih =>
    obtain ⟨hd, hv⟩ := ih
    set F : (X → ℕ → I) × Disc K → State K := fun p ↦ (step P k H τ (stackBValue P k n δ p.1)
      (State.ofDisc p.2 (state P k H τ (stackBValue P k n δ p.1) j).vmax)).1 with hF
    have hstate : (fun z ↦ state P k H τ (stackBValue P k n δ z) (j + 1)) =
        F ∘ fun z ↦ (z, (state P k H τ (stackBValue P k n δ z) j).disc) := by
      funext z
      simp only [Function.comp_apply, hF]
      rw [State.ofDisc_disc, state_succ]
    have hpair : Measurable fun z ↦ (z, (state P k H τ (stackBValue P k n δ z) j).disc) :=
      measurable_id.prodMk hd
    have h1 : Measurable fun p ↦ (F p).disc :=
      measurable_from_prod_countable_left fun d ↦ (measurable_step_stack P k H n δ τ d hv).1
    have h2 : Measurable fun p ↦ (F p).vmax :=
      measurable_from_prod_countable_left fun d ↦ (measurable_step_stack P k H n δ τ d hv).2
    refine ⟨?_, ?_⟩
    · have : (fun z ↦ (state P k H τ (stackBValue P k n δ z) (j + 1)).disc) =
          (fun p ↦ (F p).disc) ∘ fun z ↦ (z, (state P k H τ (stackBValue P k n δ z) j).disc) := by
        funext z
        exact congrArg State.disc (congrFun hstate z)
      rw [this]
      exact h1.comp hpair
    · have : (fun z ↦ (state P k H τ (stackBValue P k n δ z) (j + 1)).vmax) =
          (fun p ↦ (F p).vmax) ∘ fun z ↦ (z, (state P k H τ (stackBValue P k n δ z) j).disc) := by
        funext z
        exact congrArg State.vmax (congrFun hstate z)
      rw [this]
      exact h2.comp hpair

/- The set of the stacks for which a point is evaluated within the first `n` evaluations is
measurable. -/
theorem measurableSet_evaluatedBy (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ)
    (τ : TieRule K) (x : X) : MeasurableSet {z : X → ℕ → I | EvaluatedBy P k H n δ τ z x} := by
  have : {z : X → ℕ → I | EvaluatedBy P k H n δ τ z x} = ⋃ j,
      (fun z ↦ (state P k H τ (stackBValue P k n δ z) j).disc) ⁻¹'
        {d : Disc K | d.2.2.2.length ≤ n ∧ ∃ a ∈ d.2.2.2, point P a = x} := by
    ext z
    simp only [Set.mem_iUnion]
    rfl
  rw [this]
  exact MeasurableSet.iUnion fun j ↦
    (measurable_stackState P k H n δ τ j).1 MeasurableSpace.measurableSet_top

end Measurability

/-! ### Concentration -/

section Concentration

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/- Hoeffding's inequality for the average of the first `u` rewards of the stack at a point `x` of
`P_H`. Let the rewards `Z x u` with `x ∈ P_H` and `u < k` be measurable, independent and of mean
`f x`, and let `1 ≤ n`, `0 < δ ≤ 1` and `1 ≤ u ≤ k`. Then the average is more than its width away
from `f x` with probability at most `2δ / (n k)`. -/
theorem measure_width_lt_abs_le (P : HierarchicalPartition X K) {f : X → ℝ} {k H n : ℕ}
    {δ : ℝ} {Z : X → ℕ → Ω → I} (hmeas : ∀ x ∈ centersUpTo P H, ∀ u < k, Measurable (Z x u))
    (hindep : iIndepFun (fun p : centersUpTo P H × Fin k ↦ Z p.1 p.2) μ)
    (hmean : ∀ x ∈ centersUpTo P H, ∀ u < k, ∫ ω, (Z x u ω : ℝ) ∂μ = f x) (hn : 1 ≤ n)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) {x : X} (hx : x ∈ centersUpTo P H) {u : ℕ} (hu₁ : 1 ≤ u)
    (huk : u ≤ k) :
    μ {ω | width k n δ u < |(∑ v ∈ range u, (Z x v ω : ℝ)) / u - f x|} ≤
      ENNReal.ofReal (2 * δ / (n * k)) := by
  set x₀ : centersUpTo P H := ⟨x, hx⟩
  let g : Fin u → centersUpTo P H × Fin k := fun i ↦ (x₀, ⟨i, lt_of_lt_of_le i.2 huk⟩)
  have hg : Function.Injective g := fun i j h ↦ Fin.ext (by
    simpa [g] using congrArg (fun p : centersUpTo P H × Fin k ↦ (p.2 : ℕ)) h)
  have hind : iIndepFun (fun (i : Fin u) ω ↦ (Z x i ω : ℝ)) μ :=
    (hindep.precomp hg).comp (fun _ ↦ (Subtype.val : I → ℝ)) fun _ ↦ measurable_subtype_coe
  have hk : 1 ≤ k := hu₁.trans huk
  have hnk : 1 ≤ (n : ℝ) * k := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hL : 0 ≤ Real.log (n * k / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ₀]; linarith)
  have hHoeff := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hind
    (fun i : Fin u ↦
      (measurable_subtype_coe.comp (hmeas x hx i (lt_of_lt_of_le i.2 huk))).aemeasurable)
    (a := 0) (b := 1) (fun i : Fin u ↦ ae_of_all _ fun ω ↦ (Z x i ω).2) (width_nonneg k n δ u)
  have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  have hsub : {ω | width k n δ u < |(∑ v ∈ range u, (Z x v ω : ℝ)) / u - f x|} ⊆
      {ω | width k n δ u ≤ |(1 / (u : ℝ)) * ∑ i : Fin u, (Z x i ω : ℝ) -
        (1 / (u : ℝ)) * ∑ i : Fin u, ∫ ω', (Z x i ω' : ℝ) ∂μ|} := by
    intro ω hω
    have h1 : (1 / (u : ℝ)) * ∑ i : Fin u, (Z x i ω : ℝ) = (∑ v ∈ range u, (Z x v ω : ℝ)) / u := by
      rw [Fin.sum_univ_eq_sum_range (fun v ↦ (Z x v ω : ℝ)) u]
      ring
    have h2 : (1 / (u : ℝ)) * ∑ i : Fin u, ∫ ω', (Z x i ω' : ℝ) ∂μ = f x := by
      rw [sum_congr rfl fun (i : Fin u) _ ↦ hmean x hx i (lt_of_lt_of_le i.2 huk), sum_const,
        card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [h1, h2]
    exact hω.le
  have hbound : 2 * Real.exp (-2 * u * width k n δ u ^ 2 / (1 - 0) ^ 2) = 2 * δ / (n * k) := by
    rw [width_eq_sqrt, Real.sq_sqrt (div_nonneg hL (by positivity))]
    have : -2 * (u : ℝ) * (Real.log (n * k / δ) / (2 * u)) / (1 - 0) ^ 2 =
        -Real.log (n * k / δ) := by
      simp only [sub_zero, one_pow, div_one]
      field_simp
    rw [this, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  calc μ {ω | width k n δ u < |(∑ v ∈ range u, (Z x v ω : ℝ)) / u - f x|}
      ≤ μ {ω | width k n δ u ≤ |(1 / (u : ℝ)) * ∑ i : Fin u, (Z x i ω : ℝ) -
        (1 / (u : ℝ)) * ∑ i : Fin u, ∫ ω', (Z x i ω' : ℝ) ∂μ|} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {ω | width k n δ u ≤ |(1 / (u : ℝ)) * ∑ i : Fin u, (Z x i ω : ℝ) -
        (1 / (u : ℝ)) * ∑ i : Fin u, ∫ ω', (Z x i ω' : ℝ) ∂μ|}) := (ofReal_measureReal).symm
    _ ≤ ENNReal.ofReal (2 * δ / (n * k)) := ENNReal.ofReal_le_ofReal (hHoeff.trans hbound.le)

/- The concentration of the estimates for the run on the stacks. Let the rewards `Z x u` with
`x ∈ P_H` and `u < k` be measurable, independent and of mean `f x`, and let `0 < δ`. Then the set
of the `ω` such that, at every point evaluated within the first `n` evaluations of the run on the
stacks, the average of the first `u` rewards of the stack is within the width of `u` of `f x`
for every `1 ≤ u ≤ k`, has measure (`μ.real`, an outer measure) at least `1 - 2δ`. -/
theorem measureReal_stack_accurate_ge (P : HierarchicalPartition X K) {f : X → ℝ} {k H n : ℕ}
    {δ : ℝ} (τ : TieRule K) {Z : X → ℕ → Ω → I}
    (hmeas : ∀ x ∈ centersUpTo P H, ∀ u < k, Measurable (Z x u))
    (hindep : iIndepFun (fun p : centersUpTo P H × Fin k ↦ Z p.1 p.2) μ)
    (hmean : ∀ x ∈ centersUpTo P H, ∀ u < k, ∫ ω, (Z x u ω : ℝ) ∂μ = f x) (hδ : 0 < δ) :
    1 - 2 * δ ≤ μ.real {ω | ∀ x, EvaluatedBy P k H n δ τ (fun y u ↦ Z y u ω) x →
      ∀ u ∈ Icc 1 k, |(∑ v ∈ range u, (Z x v ω : ℝ)) / u - f x| ≤ width k n δ u} := by
  classical
  set G := {ω | ∀ x, EvaluatedBy P k H n δ τ (fun y u ↦ Z y u ω) x →
      ∀ u ∈ Icc 1 k, |(∑ v ∈ range u, (Z x v ω : ℝ)) / u - f x| ≤ width k n δ u} with hGdef
  by_cases h2δ : 1 ≤ 2 * δ
  · linarith [measureReal_nonneg (μ := μ) (s := G)]
  push Not at h2δ
  have hδ₁ : δ ≤ 1 := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hG : G = Set.univ := by
      ext ω
      simp only [hGdef, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rintro x ⟨j, hlen, a, ha, -⟩
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)] at ha
      exact absurd ha List.not_mem_nil
    rw [hG, probReal_univ]
    linarith
  set E : X → Set Ω := fun x ↦ {ω | EvaluatedBy P k H n δ τ (fun y u ↦ Z y u ω) x} with hEdef
  set D : X → ℕ → Set Ω := fun x u ↦
    {ω | width k n δ u < |(∑ v ∈ range u, (Z x v ω : ℝ)) / u - f x|} with hDdef
  have hcompl : Gᶜ ⊆ ⋃ x ∈ centersUpTo P H, ⋃ u ∈ Icc 1 k, E x ∩ D x u := by
    intro ω hω
    simp only [hGdef, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, exists_prop]
      at hω
    obtain ⟨x, hx, u, hu, hlt⟩ := hω
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨x, mem_centersUpTo_of_evaluatedBy hx, u, hu, hx, hlt⟩
  have hmeasι : ∀ p : centersUpTo P H × Fin k, Measurable (Z p.1 p.2) :=
    fun p ↦ hmeas p.1 p.1.2 p.2 p.2.2
  -- The factorisation: `E x` depends only on the first `k` rewards at the other points of `P_H`
  -- (`evaluatedBy_iff_of_eqOn`), and `D x u` only on the first `k` rewards at `x`; these two
  -- families are independent, so `μ (E x ∩ D x u) = μ (E x) μ (D x u)`.
  have hprod : ∀ x ∈ centersUpTo P H, MeasurableSet (E x) ∧
      ∀ u ∈ Icc 1 k, μ (E x ∩ D x u) = μ (E x) * μ (D x u) := by
    intro x hx
    set x₀ : centersUpTo P H := ⟨x, hx⟩
    let S : Finset (centersUpTo P H × Fin k) := univ.filter fun p ↦ p.1 ≠ x₀
    let T : Finset (centersUpTo P H × Fin k) := univ.filter fun p ↦ p.1 = x₀
    have hST : Disjoint S T := disjoint_filter.2 fun p _ h1 h2 ↦ h1 h2
    have hind := hindep.indepFun_finset S T hST hmeasι
    let ext : (S → I) → X → ℕ → I := fun w y u ↦
      if hy : y ∈ centersUpTo P H then if hu : u < k then if hne : y ≠ x then
        w ⟨(⟨y, hy⟩, ⟨u, hu⟩), mem_filter.2 ⟨mem_univ _, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
      else 0 else 0 else 0
    have hext : Measurable ext := by
      refine measurable_pi_iff.2 fun y ↦ measurable_pi_iff.2 fun u ↦ ?_
      simp only [ext]
      split_ifs
      · exact measurable_pi_apply _
      all_goals exact measurable_const
    have hEset : MeasurableSet (ext ⁻¹' {z | EvaluatedBy P k H n δ τ z x}) :=
      hext (measurableSet_evaluatedBy P k H n δ τ x)
    have hE : E x = (fun ω (i : S) ↦ Z i.1.1 i.1.2 ω) ⁻¹'
        (ext ⁻¹' {z | EvaluatedBy P k H n δ τ z x}) := by
      ext ω
      simp only [hEdef, Set.mem_ofPred_eq, Set.mem_preimage]
      refine evaluatedBy_iff_of_eqOn P k H n δ τ fun y hy hyx u hu ↦ ?_
      simp [ext, hy, hu, hyx]
    have hSmeas : Measurable fun ω (i : S) ↦ Z i.1.1 i.1.2 ω :=
      measurable_pi_iff.2 fun i ↦ hmeasι i.1
    refine ⟨hE ▸ hSmeas hEset, fun u hu ↦ ?_⟩
    let get : (T → I) → ℕ → ℝ := fun w v ↦
      if hv : v < k then (w ⟨(x₀, ⟨v, hv⟩), mem_filter.2 ⟨mem_univ _, rfl⟩⟩ : ℝ) else 0
    have hget : ∀ v, Measurable fun w ↦ get w v := by
      intro v
      simp only [get]
      split_ifs
      · exact measurable_subtype_coe.comp (measurable_pi_apply _)
      · exact measurable_const
    have hDset : MeasurableSet
        {w : T → I | width k n δ u < |(∑ v ∈ range u, get w v) / u - f x|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (((Finset.measurable_sum _ fun v _ ↦ hget v).div_const _).sub_const _))
    have hD : D x u = (fun ω (i : T) ↦ Z i.1.1 i.1.2 ω) ⁻¹'
        {w : T → I | width k n δ u < |(∑ v ∈ range u, get w v) / u - f x|} := by
      ext ω
      simp only [hDdef, Set.mem_ofPred_eq, Set.mem_preimage]
      have : ∑ v ∈ range u, get (fun i : T ↦ Z i.1.1 i.1.2 ω) v =
          ∑ v ∈ range u, (Z x v ω : ℝ) := by
        refine sum_congr rfl fun v hv ↦ ?_
        have hvk : v < k := lt_of_lt_of_le (mem_range.1 hv) (mem_Icc.1 hu).2
        simp [get, hvk, x₀]
      rw [this]
    rw [hE, hD]
    exact hind.measure_inter_preimage_eq_mul _ _ hEset hDset
  have hsumE : ∑ x ∈ centersUpTo P H, μ (E x) ≤ n := by
    have hpt : ∀ ω, ∑ x ∈ centersUpTo P H, (E x).indicator (1 : Ω → ℝ≥0∞) ω ≤ n := by
      intro ω
      have : ∑ x ∈ centersUpTo P H, (E x).indicator (1 : Ω → ℝ≥0∞) ω =
          ((centersUpTo P H).filter fun x ↦
            EvaluatedBy P k H n δ τ (fun y u ↦ Z y u ω) x).card := by
        rw [card_filter]
        push_cast
        refine sum_congr rfl fun x _ ↦ ?_
        simp [Set.indicator, hEdef]
      rw [this]
      exact_mod_cast card_filter_evaluatedBy_le P k H n δ τ _ _
    calc ∑ x ∈ centersUpTo P H, μ (E x)
        = ∑ x ∈ centersUpTo P H, ∫⁻ ω, (E x).indicator 1 ω ∂μ :=
          sum_congr rfl fun x hx ↦ (lintegral_indicator_one (hprod x hx).1).symm
      _ = ∫⁻ ω, ∑ x ∈ centersUpTo P H, (E x).indicator 1 ω ∂μ :=
          (lintegral_finsetSum' _ fun x hx ↦
            (measurable_one.indicator (hprod x hx).1).aemeasurable).symm
      _ ≤ ∫⁻ _, (n : ℝ≥0∞) ∂μ := lintegral_mono hpt
      _ = n := by simp
  have hD : ∀ x ∈ centersUpTo P H, ∀ u ∈ Icc 1 k, μ (D x u) ≤ ENNReal.ofReal (2 * δ / (n * k)) :=
    fun x hx u hu ↦ measure_width_lt_abs_le P hmeas hindep hmean hn hδ hδ₁ hx
      (mem_Icc.1 hu).1 (mem_Icc.1 hu).2
  have hcK : (k : ℝ≥0∞) * ENNReal.ofReal (2 * δ / (n * k)) ≤ ENNReal.ofReal (2 * δ / n) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp
  have hGc : μ Gᶜ ≤ ENNReal.ofReal (2 * δ) := by
    calc μ Gᶜ ≤ μ (⋃ x ∈ centersUpTo P H, ⋃ u ∈ Icc 1 k, E x ∩ D x u) := measure_mono hcompl
      _ ≤ ∑ x ∈ centersUpTo P H, μ (⋃ u ∈ Icc 1 k, E x ∩ D x u) := measure_biUnion_finset_le _ _
      _ ≤ ∑ x ∈ centersUpTo P H, ∑ u ∈ Icc 1 k, μ (E x ∩ D x u) :=
          sum_le_sum fun x _ ↦ measure_biUnion_finset_le _ _
      _ = ∑ x ∈ centersUpTo P H, μ (E x) * ∑ u ∈ Icc 1 k, μ (D x u) :=
          sum_congr rfl fun x hx ↦ by
            rw [mul_sum]
            exact sum_congr rfl fun u hu ↦ (hprod x hx).2 u hu
      _ ≤ ∑ x ∈ centersUpTo P H, μ (E x) * ENNReal.ofReal (2 * δ / n) := by
          refine sum_le_sum fun x hx ↦ mul_le_mul' le_rfl ?_
          calc ∑ u ∈ Icc 1 k, μ (D x u) ≤ ∑ _u ∈ Icc 1 k, ENNReal.ofReal (2 * δ / (n * k)) :=
                sum_le_sum (hD x hx)
            _ = (k : ℝ≥0∞) * ENNReal.ofReal (2 * δ / (n * k)) := by
                rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
                simp
            _ ≤ ENNReal.ofReal (2 * δ / n) := hcK
      _ = (∑ x ∈ centersUpTo P H, μ (E x)) * ENNReal.ofReal (2 * δ / n) := (sum_mul _ _ _).symm
      _ ≤ n * ENNReal.ofReal (2 * δ / n) := mul_le_mul' hsumE le_rfl
      _ = ENNReal.ofReal (2 * δ) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
          congr 1
          field_simp
  have h1 : (1 : ℝ≥0∞) ≤ μ G + ENNReal.ofReal (2 * δ) :=
    calc (1 : ℝ≥0∞) = μ (G ∪ Gᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ μ G + μ Gᶜ := measure_union_le _ _
      _ ≤ μ G + ENNReal.ofReal (2 * δ) := add_le_add le_rfl hGc
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
    ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at h2
  rw [measureReal_def]
  linarith

/-- **Concentration of the estimates of StoSOO.** Let `P` be a hierarchical partition
(`HierarchicalPartition`) of a set `𝒳` with branching factor `K`, and `P_H` the finite set of the
centers of its nodes of depth at most `H` (`centersUpTo`). Fix natural numbers `k`, `H` and `n`, a
real number `δ > 0`, a rule `τ` to break ties (`TieRule`), a probability measure `μ` on a
measurable space `Ω`, and a function `f : 𝒳 → ℝ`. Let `Z x u ω ∈ [0, 1]`, for `x ∈ 𝒳`, `u ∈ ℕ`
and `ω ∈ Ω`, be reward stacks such that the rewards `Z x u` with `x ∈ P_H` and `u < k` are
measurable, independent (`iIndepFun`) and of mean `f x`. For each `ω`, let `y ω : ℕ → [0, 1]` be
rewards that read the stacks (`ReadsStacks`): along the steps of StoSOO (`state`) with the rule
`τ`, the parameters `k`, `H`, `n`, `δ` and the b-values (`bValue`) of the rewards `y ω`, each of the
first `n` evaluations, at a point `x` with `c` earlier evaluations at `x`, has the reward
`Z x c ω`. Then the set of the `ω` such that the estimates are accurate (`Accurate`) after every
step of StoSOO with the rewards `y ω` that has made at most `n` evaluations has measure
(`μ.real`) at least `1 - 2δ`. The estimates after a step are accurate when, at every point `x`
evaluated `T ≥ 1` times, the average `μ̂` of the rewards there satisfies
`|μ̂ - f x| ≤ (log (n k / δ) / (2 T)) ^ (1/2)`, where `log` is the real logarithm (`log 0 = 0`) and
the power `1/2` is a real power.

The sources' statement is corrected here. Lemma 1 of the ICML paper (p. 22) reads: "Let ξ be the
event under which all average estimates are within their widths: ξ ≝ {∀h, i, t s.t. h ≥ 0, 1 ≤ i <
K^h, 1 ≤ t ≤ n, and T_{h,j}(t) > 0 : |µ̂_{h,j}(t) − f(x_{h,j})| ≤ √(log(nk/δ)/(2T_{h,j}(t)))}, then
P(ξ) ≥ 1 − δ." Its proof (p. 22) bounds the probability of each of these two-sided events from below
by `1 − δ / (n k)`, "using Chernoff-Hoeffding’s inequality", for rewards with `|r_t| ≤ 1` (p. 22),
and ends with a union bound "over all values of 1 ≤ i ≤ n and 1 ≤ u ≤ k" (p. 22), where `i` numbers
the sampled nodes in the order of their first evaluation and `u` the counts. For `1 ≤ n`,
`1 ≤ u ≤ k` and `0 < δ ≤ 1`, Hoeffding's inequality bounds the probability that the average of `u`
independent rewards in an interval of length `1` is at least `t` away from its mean by
`2 exp (-2 u t²)`, which is `2δ / (n k)` at the width `t = (log (n k / δ) / (2 u)) ^ (1/2)`: the
factor `2` comes from the two sides, and for rewards with `|r_t| ≤ 1`, in an interval of length `2`,
the bound is weaker. For such rewards the lemma is false as stated, for the paper's Algorithm 1,
which counts the evaluations per node and sets `b_max = −∞` at the start of each sweep: take
`K = 2`, `h_max ≥ 1`, `n = 3`, `k = 1`, `δ = 1/2`, and at every point the rewards `-1` and `1` with
probability `1/2` each, so that `f = 0`. Algorithm 1 evaluates the root; at the next sweep the root
has `k` evaluations and a b-value at least `b_max = −∞`, even a negative one, so it is expanded;
then its two children are evaluated, whatever the ties, among them the node `(1, 1)` that `ξ`
covers. After that evaluation the average at `(1, 1)` is at distance `1` from `f`, above the width
`(log 6 / 2) ^ (1/2) < 1`, so that `P(ξ) = 0 < 1 − δ`. The union bound gives `1 - 2δ`, the
probability stated here, for rewards in `[0, 1]` as in `StoSOO`; for `2δ ≥ 1` this bound holds
trivially, so it holds for every `δ > 0`. The proof also uses that "the (Y_i^s)_s are conditionally
independent given this node" (p. 22); here the first `k` rewards at a point, the only ones the run
reads there, are independent of the event that the point is evaluated, which depends only on the
first `k` rewards at the other points of `P_H` (`evaluatedBy_iff_of_eqOn`). The monograph
(version hal-00747575v5, Section 4.2.1, p. 78) states for StoSOO: "We have the property that for any
η > 0, defining the event ξ as in (3.10), Lemma 3.4 implies that P(ξ) ≥ 1 − η." The width of the
event (3.10) (p. 46), `(log (n² / η) / T_{h,j}(t)) ^ (1/2)`, defined for StoOO with its own counts,
is `√2` times the width `(log (n² / η) / (2 T_{h,j}(t))) ^ (1/2)` of the b-values (4.3) (p. 78) at
the same count, so that event does not give the accuracy stated here.

The set is measurable (`measurableSet_accurate`), so that `μ.real` is its probability. The rewards
need not have identical laws, and the rewards past the first `k` of each stack, as well as those at
points outside `P_H`, are never read. Stacks of independent rewards in `[0, 1]` with a law `ν_x` at
each point `x`, a model of the sources' noisy evaluations with rewards in `[0, 1]`, are a special
case. Rewards that read given stacks always exist (`readsStacks_stackRewards`), and up to the
evaluation `n` their run is the run on the stacks (`state_eq_stack_of_readsStacks`); no condition on
`k`, `H` or `n` is needed. The counts are counted from `0`: `Z x c ω` is the reward of the
evaluation number `c + 1` at `x`. -/
theorem measureReal_accurate_ge (P : HierarchicalPartition X K) {f : X → ℝ} {k H n : ℕ}
    {δ : ℝ} (τ : TieRule K) {Z : X → ℕ → Ω → I}
    (hmeas : ∀ x ∈ centersUpTo P H, ∀ u < k, Measurable (Z x u))
    (hindep : iIndepFun (fun p : centersUpTo P H × Fin k ↦ Z p.1 p.2) μ)
    (hmean : ∀ x ∈ centersUpTo P H, ∀ u < k, ∫ ω, (Z x u ω : ℝ) ∂μ = f x) (hδ : 0 < δ)
    {y : Ω → ℕ → I} (hy : ∀ ω, ReadsStacks P k H n δ τ (fun x u ↦ Z x u ω) (y ω)) :
    1 - 2 * δ ≤ μ.real {ω | ∀ j, (state P k H τ (bValue P k n δ (y ω)) j).evals.length ≤ n →
      Accurate P k n δ f (y ω) (state P k H τ (bValue P k n δ (y ω)) j).evals} := by
  refine (measureReal_stack_accurate_ge (n := n) P τ hmeas hindep hmean hδ).trans
    (measureReal_mono fun ω hω ↦ ?_)
  intro j hlen x hx
  have hst := state_eq_stack_of_readsStacks P k H n δ τ (hy ω) j hlen
  have hreads : ∀ i (hi : i < (state P k H τ (bValue P k n δ (y ω)) j).evals.length),
      y ω i = Z (point P (state P k H τ (bValue P k n δ (y ω)) j).evals[i])
        (count P ((state P k H τ (bValue P k n δ (y ω)) j).evals.take i)
          (point P (state P k H τ (bValue P k n δ (y ω)) j).evals[i])) ω :=
    fun i hi ↦ hy ω j i hi (hi.trans_le hlen)
  have hev : EvaluatedBy P k H n δ τ (fun y u ↦ Z y u ω) x := by
    classical
    refine ⟨j, hst ▸ hlen, ?_⟩
    rw [← hst]
    rw [count_eq_countP] at hx
    obtain ⟨a, ha, hpa⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero hx)
    exact ⟨a, ha, by simpa using hpa⟩
  have hc := count_le_state P k H τ (bValue P k n δ (y ω)) j x
  have hbound := hω x hev _ (mem_Icc.2 ⟨Nat.pos_of_ne_zero hx, hc⟩)
  rwa [mean, sum_evalsAt_eq_of_reads P (z := fun x u ↦ Z x u ω) hreads]

/- Let the rewards `Z x u` with `x ∈ P_H` and `u < k` be measurable, and let the rewards `y ω`
read the stacks for every `ω`. Then the set of the `ω` such that the estimates are accurate after
every step of StoSOO with the rewards `y ω` that has made at most `n` evaluations is measurable:
it depends on `ω` only through the first `k` rewards of the stacks at the points of `P_H`, through
the run on the stacks. -/
theorem measurableSet_accurate (P : HierarchicalPartition X K) {f : X → ℝ} {k H n : ℕ} {δ : ℝ}
    (τ : TieRule K) {Z : X → ℕ → Ω → I}
    (hmeas : ∀ x ∈ centersUpTo P H, ∀ u < k, Measurable (Z x u)) {y : Ω → ℕ → I}
    (hy : ∀ ω, ReadsStacks P k H n δ τ (fun x u ↦ Z x u ω) (y ω)) :
    MeasurableSet {ω | ∀ j, (state P k H τ (bValue P k n δ (y ω)) j).evals.length ≤ n →
      Accurate P k n δ f (y ω) (state P k H τ (bValue P k n δ (y ω)) j).evals} := by
  classical
  -- The stacks cut to the points of `P_H` and their first `k` rewards.
  set W : Ω → X → ℕ → I := fun ω x u ↦
    if x ∈ centersUpTo P H ∧ u < k then Z x u ω else 0 with hWdef
  have hW : Measurable W := by
    refine measurable_pi_iff.2 fun x ↦ measurable_pi_iff.2 fun u ↦ ?_
    simp only [hWdef]
    split_ifs with h
    · exact hmeas x h.1 u h.2
    · exact measurable_const
  have hZW : ∀ ω, ∀ x ∈ centersUpTo P H, ∀ u < k, Z x u ω = W ω x u := fun ω x hx u hu ↦ by
    simp [hWdef, hx, hu]
  -- The event in terms of the run on the cut stacks.
  let R : (X → ℕ → I) → Disc K → Prop := fun z d ↦ d.2.2.2.length ≤ n →
    ∀ x ∈ (d.2.2.2.map (point P)).toFinset,
      |(∑ v ∈ range (count P d.2.2.2 x), (z x v : ℝ)) / count P d.2.2.2 x - f x| ≤
        width k n δ (count P d.2.2.2 x)
  have hcount : ∀ (ev : List (Node K)) (x : X), count P ev x ≠ 0 ↔
      x ∈ (ev.map (point P)).toFinset := by
    intro ev x
    rw [count_eq_countP, List.mem_toFinset, List.mem_map, Ne, List.countP_eq_zero]
    simp only [decide_eq_true_eq, not_forall, not_not, exists_prop]
  have hset : {ω | ∀ j, (state P k H τ (bValue P k n δ (y ω)) j).evals.length ≤ n →
      Accurate P k n δ f (y ω) (state P k H τ (bValue P k n δ (y ω)) j).evals} =
      ⋂ j, {ω | R (W ω) (state P k H τ (stackBValue P k n δ (W ω)) j).disc} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    have hst : ∀ j, state P k H τ (stackBValue P k n δ fun x u ↦ Z x u ω) j =
        state P k H τ (stackBValue P k n δ (W ω)) j :=
      state_stack_eq_of_eqOn_centersUpTo P k H n δ τ (hZW ω)
    refine forall_congr' fun j ↦ ?_
    -- When either run has made at most `n` evaluations, the two runs agree up to step `j`.
    have hiff : ∀ (hy' : (state P k H τ (bValue P k n δ (y ω)) j) =
        state P k H τ (stackBValue P k n δ (W ω)) j),
        ((state P k H τ (bValue P k n δ (y ω)) j).evals.length ≤ n →
          Accurate P k n δ f (y ω) (state P k H τ (bValue P k n δ (y ω)) j).evals) ↔
        R (W ω) (state P k H τ (stackBValue P k n δ (W ω)) j).disc := by
      intro heq
      simp only [R, State.disc, heq]
      refine imp_congr_right fun hlen ↦ ?_
      have hreads : ∀ i (hi : i < (state P k H τ (stackBValue P k n δ (W ω)) j).evals.length),
          y ω i = Z (point P (state P k H τ (stackBValue P k n δ (W ω)) j).evals[i])
            (count P ((state P k H τ (stackBValue P k n δ (W ω)) j).evals.take i)
              (point P (state P k H τ (stackBValue P k n δ (W ω)) j).evals[i])) ω := by
        intro i hi
        have := hy ω j i (heq ▸ hi) (hi.trans_le hlen)
        simp only [heq] at this
        exact this
      have hsum : ∀ x ∈
          ((state P k H τ (stackBValue P k n δ (W ω)) j).evals.map (point P)).toFinset,
          ∑ v ∈ range (count P (state P k H τ (stackBValue P k n δ (W ω)) j).evals x),
            (Z x v ω : ℝ) =
          ∑ v ∈ range (count P (state P k H τ (stackBValue P k n δ (W ω)) j).evals x),
            (W ω x v : ℝ) := by
        intro x hx
        have hxP : x ∈ centersUpTo P H := by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
          exact point_mem_centersUpTo (fst_le_of_mem_evals P k H τ _ j a ha)
        refine sum_congr rfl fun v hv ↦ ?_
        rw [hZW ω x hxP v ((mem_range.1 hv).trans_le (count_le_state P k H τ _ j x))]
      constructor
      · intro hacc x hx
        have h := hacc x ((hcount _ x).2 hx)
        rwa [mean, sum_evalsAt_eq_of_reads P (z := fun x u ↦ Z x u ω) hreads, hsum x hx] at h
      · intro hR x hx0
        have hx := (hcount _ x).1 hx0
        rw [mean, sum_evalsAt_eq_of_reads P (z := fun x u ↦ Z x u ω) hreads, hsum x hx]
        exact hR x hx
    by_cases h1 : (state P k H τ (bValue P k n δ (y ω)) j).evals.length ≤ n
    · exact hiff ((state_eq_stack_of_readsStacks P k H n δ τ (hy ω) j h1).trans (hst j))
    by_cases h2 : (state P k H τ (stackBValue P k n δ (W ω)) j).evals.length ≤ n
    · exact hiff ((state_eq_stack_of_readsStacks' P k H n δ τ (hy ω) j (hst j ▸ h2)).trans
        (hst j))
    · exact ⟨fun _ hlen ↦ absurd hlen h2, fun _ hlen ↦ absurd hlen h1⟩
  rw [hset]
  refine MeasurableSet.iInter fun j ↦ ?_
  have hd : Measurable fun ω ↦ (state P k H τ (stackBValue P k n δ (W ω)) j).disc :=
    (measurable_stackState P k H n δ τ j).1.comp hW
  have hRd : ∀ d : Disc K, MeasurableSet {z : X → ℕ → I | R z d} := by
    intro d
    by_cases hlen : d.2.2.2.length ≤ n
    · have : {z : X → ℕ → I | R z d} = ⋂ x ∈ (d.2.2.2.map (point P)).toFinset,
          {z | |(∑ v ∈ range (count P d.2.2.2 x), (z x v : ℝ)) / count P d.2.2.2 x - f x| ≤
            width k n δ (count P d.2.2.2 x)} := by
        ext z
        simp [R, hlen]
      rw [this]
      refine Finset.measurableSet_biInter _ fun x _ ↦ measurableSet_le ?_ measurable_const
      exact continuous_abs.measurable.comp (((Finset.measurable_sum _ fun v _ ↦
        measurable_subtype_coe.comp ((measurable_pi_apply v).comp
          (measurable_pi_apply x))).div_const _).sub_const _)
    · have : {z : X → ℕ → I | R z d} = Set.univ := by
        ext z
        simp [R, hlen]
      rw [this]
      exact MeasurableSet.univ
  have hprod : MeasurableSet {p : (X → ℕ → I) × Disc K | R p.1 p.2} := by
    have : {p : (X → ℕ → I) × Disc K | R p.1 p.2} = ⋃ d : Disc K, {z | R z d} ×ˢ {d} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨p.2, h, rfl⟩, fun ⟨d, h, hd⟩ ↦ hd ▸ h⟩
    rw [this]
    exact MeasurableSet.iUnion fun d ↦ (hRd d).prod (MeasurableSet.singleton d)
  exact (hW.prodMk hd) hprod

end Concentration

end StoSOO

end Cslib.MachineLearning.OptimisticOptimization
