/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.ExplorationTree
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Stochastic simultaneous optimistic optimization (StoSOO)

StoSOO optimizes a function from rewards in `[0, 1]`, one for each evaluation (in the sources,
noisy evaluations of the function at the evaluated points), on a space `X` with a hierarchical
partition (`HierarchicalPartition`) of branching factor `K`. It has
four parameters: the number `k` of evaluations of a point before its node is expanded, the maximal
depth `H`, the budget `n` and a confidence level `δ`, and it is given a rule to break ties. It keeps
an exploration tree `T` (`IsExplorationTree`) and evaluates only centers of its nodes. The count of
a node is the number of evaluations made so far at its center, its average the average of their
rewards, and its b-value is `+∞` for a count `0`, and otherwise its average plus
`(log (n k / δ) / (2 count)) ^ (1/2)`. StoSOO repeats sweeps: a sweep sets `v_max = 0` and
`h_top = min (depth T) H`, and for `h = 0, …, h_top` takes a leaf of depth `h` of largest b-value;
if its b-value is at least `v_max`, it sets `v_max` to it and evaluates its center if its count is
less than `k`, and expands it otherwise. After `n` evaluations it returns the center of an expanded
node of largest average.

## Main definitions

* `StoSOO.TieRule`: a rule to break ties, which chooses a node in each nonempty finite set of
  nodes; `StoSOO.TieRule.lex` chooses the one of smallest depth, then smallest index.
* `StoSOO.count`, `StoSOO.mean`, `StoSOO.bValue`: the count, the average and the b-value of a node,
  for the list of the nodes evaluated so far and the rewards of the evaluations.
* `StoSOO.State`, `StoSOO.step`: the state of StoSOO between two steps (the tree, the position in
  the current sweep, `v_max` and the nodes evaluated), and one step, at one depth of a sweep.
* `StoSOO.IsRun`: the runs of StoSOO, for the rewards of its evaluations and a rule to break ties.
* `StoSOO.width`, `StoSOO.eps`: the confidence width `(log (n k / δ) / (2 u)) ^ (1/2)` of an
  average of `u` rewards, and `ε`, the width for `u = k`.
* `StoSOO.Accurate`: the estimates are accurate for a function `f`, every average within the
  width of its count of the value of `f`.
* `StoSOO.sweepStart`: the steps at which the sweeps of StoSOO start.

## Main statements

* `StoSOO.isRun_iff`: `IsRun` with the b-values `bValue` and the averages `mean`, which its
  definition spells out.
* `StoSOO.IsRun.unique`: given the rewards and the rule to break ties, StoSOO has at most one run.
* `StoSOO.isExplorationTree_tree`: the tree of StoSOO is an exploration tree at every step.
* `StoSOO.expanded_nonempty`: after `k + 1` evaluations the tree has an expanded node, so this
  condition of `IsRun` follows from `k + 1 ≤ n`.
* `StoSOO.count_le_state`, `StoSOO.top_le_state`, `StoSOO.fst_le_of_mem_evals`: the count at every
  point stays at most `k`, and the largest depth of a sweep and the depth of every evaluated node
  at most `H`.
* `StoSOO.state_add_of_level_eq_zero`, `StoSOO.state_add_top_add_two`: a sweep that starts at the
  level `0` visits the depths `0, …, top` in order, one per step, and the next sweep starts
  `top + 2` steps after it, with `v_max = 0` and the largest depth `min (depth T) H`.

## Conventions

Depths, indices and evaluations are counted from `0`: the rewards are a sequence `y : ℕ → [0, 1]`,
`y j` the reward of the evaluation `j + 1`. The steps of a run are the depths of its sweeps, and the
start of each sweep, one at a time (`step`). The definitions take any type `X`, any `k`, `H`, `n`
and `δ`; a run (`IsRun`) adds the conditions `1 ≤ k`, `k + 1 ≤ n ≤ k m_H` and `0 < δ < 1`. These
conditions are this formalization's: the sources ask for `k > 0` and `δ > 0`, or `η > 0`. The
algorithm is a reading of the monograph's Figure 4.8 with the constant depth function `h_max(t) = H`
and `η = n δ / k`, not a transcription of it. The figure computes the b-values at the start of each
sweep ("For each leaf (h, j) ∈ L_t, compute the b-values b_{h,j}(t) according to (4.3)"), and does
not say whether they are computed again after an evaluation within the sweep, nor which b-values the
new leaves get, nor how ties are broken; here every b-value is that of the evaluations made so far,
and a fixed rule breaks the ties. As in the figure, the evaluations are counted at each point,
`v_max` starts at `0` and is set before an evaluation as before an expansion, and the returned point
has the largest average among all the expanded nodes. The 2013 paper's Algorithm 1 differs further:
it starts from `t ← 0` and `b_max ← −∞`, counts the evaluations of each node, sets `b_max` only when
it expands a node, and returns the point of largest average among the deepest expanded nodes.

## References

* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 4.2, equation (4.3) and Figure 4.8.
* M. Valko, A. Carpentier and R. Munos, *Stochastic simultaneous optimistic optimization*,
  Proceedings of the 30th International Conference on Machine Learning (ICML 2013), Section 3.2,
  equation (4) and Algorithm 1.
-/

@[expose] public section

open Finset unitInterval

namespace Cslib.MachineLearning.OptimisticOptimization

namespace StoSOO

variable {X : Type*} {K : ℕ}

/-! ### Rules to break ties -/

/- A rule to break ties: it chooses one node in each nonempty finite set of nodes. -/
structure TieRule (K : ℕ) where
  /-- The node chosen in a finite set of nodes. -/
  choose : Finset (Node K) → Node K
  /-- The node chosen in a nonempty finite set belongs to it. -/
  choose_mem : ∀ S : Finset (Node K), S.Nonempty → choose S ∈ S

/- The order on nodes by depth, then index. -/
@[instance_reducible]
def nodeOrder (K : ℕ) : LinearOrder (Node K) :=
  LinearOrder.lift' (fun a : Node K ↦ toLex (a.1, (a.2 : ℕ))) fun a b h ↦ by
    simp only [toLex_inj, Prod.mk.injEq] at h
    exact Node.ext_iff'.2 h

/- The rule that chooses the node of smallest depth, then smallest index. -/
def TieRule.lex (K : ℕ) : TieRule K where
  choose S := if h : S.Nonempty then @Finset.min' _ (nodeOrder K) S h else Node.root
  choose_mem S h := by
    simp only [h, dite_true]
    exact @Finset.min'_mem _ (nodeOrder K) S h

/- A node of a finite set `S` at which `v` is largest, the one the rule `τ` chooses among them; the
root when `S` is empty. -/
noncomputable def TieRule.argmax (τ : TieRule K) {β : Type*} [LinearOrder β] (S : Finset (Node K))
    (v : Node K → β) : Node K :=
  if h : S.Nonempty then τ.choose (S.filter fun a ↦ v a = S.sup' h v) else Node.root

theorem TieRule.argmax_mem (τ : TieRule K) {β : Type*} [LinearOrder β] {S : Finset (Node K)}
    (h : S.Nonempty) (v : Node K → β) : τ.argmax S v ∈ S := by
  simp only [TieRule.argmax, h, ↓reduceDIte]
  obtain ⟨a, ha, he⟩ := exists_mem_eq_sup' h v
  exact (mem_filter.1 (τ.choose_mem (S.filter fun a ↦ v a = S.sup' h v)
    ⟨a, mem_filter.2 ⟨ha, he.symm⟩⟩)).1

theorem TieRule.le_argmax (τ : TieRule K) {β : Type*} [LinearOrder β] {S : Finset (Node K)}
    (v : Node K → β) {a : Node K} (ha : a ∈ S) : v a ≤ v (τ.argmax S v) := by
  have h : S.Nonempty := ⟨a, ha⟩
  simp only [TieRule.argmax, h, ↓reduceDIte]
  obtain ⟨b, hb, he⟩ := exists_mem_eq_sup' h v
  rw [(mem_filter.1 (τ.choose_mem (S.filter fun a ↦ v a = S.sup' h v)
    ⟨b, mem_filter.2 ⟨hb, he.symm⟩⟩)).2]
  exact le_sup' v ha

theorem TieRule.argmax_eq_of_forall_lt (τ : TieRule K) {β : Type*} [LinearOrder β]
    {S : Finset (Node K)} {v : Node K → β} {a : Node K} (ha : a ∈ S)
    (h : ∀ b ∈ S, b ≠ a → v b < v a) : τ.argmax S v = a := by
  by_contra hne
  have hm := τ.argmax_mem ⟨a, ha⟩ v
  exact absurd (τ.le_argmax v ha) (not_le.2 (h _ hm hne))

theorem TieRule.argmax_eq_choose_filter (τ : TieRule K) {β : Type*} [LinearOrder β]
    {S : Finset (Node K)} {v : Node K → β} {m : β} (hm : ∃ a ∈ S, v a = m)
    (hle : ∀ a ∈ S, v a ≤ m) : τ.argmax S v = τ.choose (S.filter fun a ↦ v a = m) := by
  obtain ⟨a, ha, rfl⟩ := hm
  have hS : S.Nonempty := ⟨a, ha⟩
  have he : S.sup' hS v = v a := le_antisymm (sup'_le hS v hle) (le_sup' v ha)
  simp only [TieRule.argmax, hS, ↓reduceDIte, he]

theorem TieRule.argmax_singleton (τ : TieRule K) {β : Type*} [LinearOrder β] (a : Node K)
    (v : Node K → β) : τ.argmax {a} v = a :=
  τ.argmax_eq_of_forall_lt (mem_singleton_self a) fun _ hb hba ↦ absurd (mem_singleton.1 hb) hba

theorem TieRule.argmax_of_forall_eq (τ : TieRule K) {β : Type*} [LinearOrder β]
    {S : Finset (Node K)} {v : Node K → β} (hS : S.Nonempty) (h : ∀ a ∈ S, ∀ b ∈ S, v a = v b) :
    τ.argmax S v = τ.choose S := by
  simp only [TieRule.argmax, hS, ↓reduceDIte]
  congr 1
  refine filter_true_of_mem fun a ha ↦ le_antisymm (le_sup' v ha) ?_
  obtain ⟨b, hb, he⟩ := exists_mem_eq_sup' hS v
  rw [he, h b hb a ha]

theorem TieRule.argmax_congr (τ : TieRule K) {β : Type*} [LinearOrder β] {S : Finset (Node K)}
    {v v' : Node K → β} (h : ∀ a ∈ S, v a = v' a) : τ.argmax S v = τ.argmax S v' := by
  unfold TieRule.argmax
  split_ifs with hS
  · have hsup : S.sup' hS v = S.sup' hS v' := Finset.sup'_congr hS rfl h
    congr 1
    exact Finset.filter_congr fun a ha ↦ by rw [h a ha, hsup]
  · rfl

/-! ### Counts, averages and b-values -/

/- The center `x_{h,i}` of the cell of the node `a = (h, i)`. -/
def point (P : HierarchicalPartition X K) (a : Node K) : X := P.center a.1 a.2

open Classical in
/- The evaluations made at the point `x`, among those at the nodes of the list `ev`: the
positions `j` whose node has center `x`. -/
noncomputable def evalsAt (P : HierarchicalPartition X K) (ev : List (Node K)) (x : X) :
    Finset (Fin ev.length) :=
  univ.filter fun j ↦ point P ev[j] = x

/- The number of evaluations made at the point `x`, among those at the nodes of the list `ev`. -/
noncomputable def count (P : HierarchicalPartition X K) (ev : List (Node K)) (x : X) : ℕ :=
  (evalsAt P ev x).card

theorem count_nil (P : HierarchicalPartition X K) (x : X) : count P [] x = 0 := by
  simp [count, evalsAt]

open Classical in
theorem count_cons (P : HierarchicalPartition X K) (a : Node K) (ev : List (Node K)) (x : X) :
    count P (a :: ev) x = (if point P a = x then 1 else 0) + count P ev x := by
  simp only [count, evalsAt, Finset.card_filter]
  change (∑ i : Fin (ev.length + 1), if point P (a :: ev)[i] = x then 1 else 0) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.getElem_fin, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero,
    Fin.val_succ, List.getElem_cons_succ, sum_boole, Nat.cast_id, Nat.add_right_cancel_iff]
  exact if_congr Iff.rfl rfl rfl

/- The average of the rewards of the evaluations made at the point `x`, among those at the nodes of
the list `ev`, the evaluation `j` having reward `y j`; `0` when there are none. -/
noncomputable def mean (P : HierarchicalPartition X K) (ev : List (Node K)) (y : ℕ → I) (x : X) :
    ℝ :=
  (∑ j ∈ evalsAt P ev x, (y j : ℝ)) / count P ev x

/- The b-value of the node `a` after the evaluations at the nodes of the list `ev`, with rewards
`y`: `+∞` when its center has not been evaluated, and otherwise the average at its center plus
`(log (n k / δ) / (2 T)) ^ (1/2)`, with `T` the count at its center. -/
noncomputable def bValue (P : HierarchicalPartition X K) (k n : ℕ) (δ : ℝ) (y : ℕ → I)
    (ev : List (Node K)) (a : Node K) : EReal :=
  if count P ev (point P a) = 0 then ⊤
  else ((mean P ev y (point P a) +
    Real.rpow (Real.log (n * k / δ) / (2 * count P ev (point P a))) (1 / 2) : ℝ) : EReal)

theorem bValue_of_count_eq_zero {P : HierarchicalPartition X K} {k n : ℕ} {δ : ℝ} {y : ℕ → I}
    {ev : List (Node K)} {a : Node K} (h : count P ev (point P a) = 0) :
    bValue P k n δ y ev a = ⊤ := by
  simp only [bValue, h, ↓reduceIte]

theorem bValue_ne_top {P : HierarchicalPartition X K} {k n : ℕ} {δ : ℝ} {y : ℕ → I}
    {ev : List (Node K)} {a : Node K} (h : count P ev (point P a) ≠ 0) :
    bValue P k n δ y ev a ≠ ⊤ := by
  simp only [bValue, h, ↓reduceIte]
  exact EReal.coe_ne_top _

theorem mean_nonneg (P : HierarchicalPartition X K) (ev : List (Node K)) (y : ℕ → I) (x : X) :
    0 ≤ mean P ev y x :=
  div_nonneg (sum_nonneg fun j _ ↦ (y j).2.1) (Nat.cast_nonneg _)

theorem bValue_nonneg (P : HierarchicalPartition X K) (k n : ℕ) (δ : ℝ) (y : ℕ → I)
    (ev : List (Node K)) (a : Node K) : 0 ≤ bValue P k n δ y ev a := by
  unfold bValue
  split_ifs
  · exact le_top
  · refine EReal.coe_nonneg.2 (add_nonneg (mean_nonneg P ev y _) ?_)
    rw [Real.rpow_eq_pow, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_nonneg _

/-! ### Leaves of a depth, expanded nodes and centers -/

/- The leaves of depth `h` of a finite set `T` of nodes. -/
def leaves (T : Finset (Node K)) (h : ℕ) : Finset (Node K) :=
  T.filter fun a ↦ a.1 = h ∧ ∀ c : Fin K, a.child c ∉ T

theorem mem_leaves {T : Finset (Node K)} {h : ℕ} {a : Node K} :
    a ∈ leaves T h ↔ a.1 = h ∧ IsLeaf (T : Set (Node K)) a := by
  simp only [leaves, mem_filter, IsLeaf, mem_coe]
  tauto

open Classical in
/- The expanded nodes of a finite set `T` of nodes, as a finite set. -/
noncomputable def expanded (T : Finset (Node K)) : Finset (Node K) :=
  T.filter fun a ↦ a ∈ expandedNodes (T : Set (Node K))

theorem mem_expanded {T : Finset (Node K)} {a : Node K} :
    a ∈ expanded T ↔ a ∈ expandedNodes (T : Set (Node K)) := by
  simp only [expanded, mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ h.1

theorem expanded_eq (T : Finset (Node K)) :
    expanded T = T.filter fun a ↦ ∃ c : Fin K, a.child c ∈ T := by
  ext a
  simp only [mem_expanded, mem_expandedNodes, mem_coe, mem_filter]

theorem depth_coe (T : Finset (Node K)) : depth (T : Set (Node K)) = T.sup fun a ↦ a.1 := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp [depth]
  · refine le_antisymm ?_ (Finset.sup_le fun a ha ↦ le_depth T.finite_toSet (mem_coe.2 ha))
    obtain ⟨a, ha, he⟩ := exists_fst_eq_depth T.finite_toSet (coe_nonempty.2 hT)
    rw [← he]
    exact le_sup (f := fun a : Node K ↦ a.1) (mem_coe.1 ha)

/- The nodes of depth at most `H`. -/
def nodesUpTo (K H : ℕ) : Finset (Node K) := (range (H + 1)).sigma fun _ ↦ univ

theorem mem_nodesUpTo {H : ℕ} {a : Node K} : a ∈ nodesUpTo K H ↔ a.1 ≤ H := by
  simp [nodesUpTo]

open Classical in
/- The set `P_H` of the centers of the nodes of depth at most `H`. -/
noncomputable def centersUpTo (P : HierarchicalPartition X K) (H : ℕ) : Finset X :=
  (nodesUpTo K H).image (point P)

theorem point_mem_centersUpTo {P : HierarchicalPartition X K} {H : ℕ} {a : Node K}
    (ha : a.1 ≤ H) : point P a ∈ centersUpTo P H := by
  classical
  exact mem_image.2 ⟨a, mem_nodesUpTo.2 ha, rfl⟩

/-! ### The steps of StoSOO -/

/- The state of StoSOO between two steps: the tree `T`, the depth `level` handled next in the
current sweep, the largest depth `top` of the current sweep, `v_max`, and the list `evals` of the
nodes whose centers have been evaluated, in order. -/
structure State (K : ℕ) where
  /-- The tree. -/
  tree : Finset (Node K)
  /-- The depth handled next in the current sweep. -/
  level : ℕ
  /-- The largest depth of the current sweep. -/
  top : ℕ
  /-- The value `v_max` of the current sweep. -/
  vmax : EReal
  /-- The nodes whose centers have been evaluated, in order. -/
  evals : List (Node K)

/- What StoSOO does at a step: evaluate the center of a node, or expand a node. -/
inductive Action (K : ℕ) where
  /-- Evaluate the center of the node `a`. -/
  | eval (a : Node K)
  /-- Expand the node `a`. -/
  | expand (a : Node K)

/- The state at the start of StoSOO: the tree `{(0, 0)}`, no evaluation, and the start of the
first sweep, `v_max = 0` and `h_top = min (depth {(0, 0)}) H`. -/
noncomputable def init (H : ℕ) : State K :=
  ⟨{Node.root}, 0, min (depth ({Node.root} : Set (Node K))) H, 0, []⟩

/- One step of StoSOO from the state `s`, with the rule `τ` and the b-values `b ev a` of the nodes
`a` after the evaluations at the nodes of the list `ev`, and what it does. Past the last depth
`top` of the sweep, it starts a new sweep: `v_max = 0` and `h_top = min (depth T) H`. At a depth
`h ≤ top` where `T` has leaves, it takes the leaf `(h, i)` of largest b-value that `τ` chooses; if
its b-value is at least `v_max`, it sets `v_max` to it, and evaluates its center if the count
there is less than `k`, and expands it otherwise. Then it moves to the depth `h + 1`. -/
noncomputable def step (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) (s : State K) : State K × Option (Action K) :=
  if s.top < s.level then
    (⟨s.tree, 0, min (depth (s.tree : Set (Node K))) H, 0, s.evals⟩, none)
  else if (leaves s.tree s.level).Nonempty then
    if s.vmax ≤ b s.evals (τ.argmax (leaves s.tree s.level) (b s.evals)) then
      if count P s.evals (point P (τ.argmax (leaves s.tree s.level) (b s.evals))) < k then
        (⟨s.tree, s.level + 1, s.top, b s.evals (τ.argmax (leaves s.tree s.level) (b s.evals)),
          s.evals ++ [τ.argmax (leaves s.tree s.level) (b s.evals)]⟩,
          some (.eval (τ.argmax (leaves s.tree s.level) (b s.evals))))
      else
        (⟨s.tree ∪ univ.image (Node.child (τ.argmax (leaves s.tree s.level) (b s.evals))),
          s.level + 1, s.top, b s.evals (τ.argmax (leaves s.tree s.level) (b s.evals)), s.evals⟩,
          some (.expand (τ.argmax (leaves s.tree s.level) (b s.evals))))
    else (⟨s.tree, s.level + 1, s.top, s.vmax, s.evals⟩, none)
  else (⟨s.tree, s.level + 1, s.top, s.vmax, s.evals⟩, none)

/- The state of StoSOO after `j` steps. -/
noncomputable def state (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) : ℕ → State K
  | 0 => init H
  | j + 1 => (step P k H τ b (state P k H τ b j)).1

theorem state_succ (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) (j : ℕ) :
    state P k H τ b (j + 1) = (step P k H τ b (state P k H τ b j)).1 := rfl

/- The evaluations and expansions of the first `L` steps of StoSOO, in order. -/
noncomputable def actions (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) (L : ℕ) : List (Action K) :=
  (List.range L).filterMap fun j ↦ (step P k H τ b (state P k H τ b j)).2

/-- **Stochastic simultaneous optimistic optimization (StoSOO).** Let `(X_{h,i}, x_{h,i})` be a
hierarchical partition (`HierarchicalPartition`) of a set `𝒳` with branching factor `K`, and fix a
reward sequence `(y_j)_{j ≥ 0}` in `[0, 1]`: the evaluation number `j + 1` receives the reward
`y_j`. In the sources, the rewards come from noisy evaluations of the function to optimize at the
evaluated points, one way to supply them. StoSOO has four parameters: the number `k ≥ 1` of
evaluations of a point before its node is expanded, the maximal depth `H ≥ 0`, the budget `n` (the
number of evaluations) and a confidence level `δ ∈ (0, 1)`; it is also given a fixed rule to break
ties, such as the lexicographically smallest node `(h, i)` (smallest depth, then smallest index).
Let `P_H` be the finite set of the centers `x_{h,i}` of the nodes of depth `h ≤ H`, and
`m_H = |P_H|` its cardinality. The budget satisfies `k + 1 ≤ n ≤ k m_H`.

StoSOO keeps an exploration tree (`IsExplorationTree`) `T` and evaluates only centers of its
nodes. For a node `(h, i)`, let `T_{h,i}` be the number of evaluations made so far at the point
`x_{h,i}` and, when `T_{h,i} ≥ 1`, let `μ̂_{h,i}` be the average of their rewards. The b-value of a
node is `b_{h,i} = μ̂_{h,i} + (log (n k / δ) / (2 T_{h,i})) ^ (1/2)` if `T_{h,i} ≥ 1`, where the
power `1/2` is a real power, and `b_{h,i} = +∞` if `T_{h,i} = 0`. StoSOO starts from
`T = {(0, 0)}` and `t = 1`, and repeats sweeps while `t ≤ n`. A sweep does the following.

1. Set `v_max = 0` and `h_top = min (depth T) H` (`depth`), for the current `T`.
2. For `h = 0, 1, …, h_top`, in this order, if `t ≤ n` and `T` has leaves of depth `h`: choose
   one, `(h, i)`, whose b-value is the largest among them. If `b_{h,i} ≥ v_max`: set
   `v_max = b_{h,i}`, then evaluate `x_{h,i}` and set `t = t + 1` if `T_{h,i} < k`, and expand
   `(h, i)` otherwise; if `b_{h,i} < v_max`, do nothing at this depth.

After `n` evaluations, when `t = n + 1`, StoSOO returns the center `x(n)` of an expanded node
(`expandedNodes`) whose average `μ̂_{h,j}` is the largest among the expanded nodes. All choices
follow the tie-breaking rule. Given the rewards of its evaluations, a run of StoSOO is a sequence
of evaluations and expansions that follows these rules, makes `n` evaluations and returns a point.

In Lean, `IsRun P k H n δ τ y acts x` says that the list `acts` of evaluations and expansions,
and the point `x`, are a run of StoSOO for the partition `P`, the parameters `k`, `H`, `n` and
`δ`, the rule `τ` to break ties (`TieRule`), which chooses a node in each nonempty finite set of
nodes, and the rewards `y`, where `y j ∈ [0, 1]` is the reward of the evaluation `j + 1`. The
first conditions are those on the parameters, with `m_H` the cardinality of `centersUpTo P H`.
The b-value `b ev a` of a node `a` after the evaluations at the nodes of the list `ev` is as
above, with `T_{h,i}` the number of positions of `ev` whose node has the center of `a`
(`evalsAt`) and `μ̂_{h,i}` the average of their rewards. The run is then given by the steps of
StoSOO (`step`): each step is one depth `h` of a sweep, or the start of a sweep, and the state
after `j` steps is `state P k H τ b j`, with its tree, its position in the sweep, `v_max` and the
list of the nodes evaluated. The run ends with the step `L` that makes the evaluation `n`, `acts`
lists the evaluations and expansions of its steps, and `x` is the center of the expanded node of
largest average that `τ` chooses. That the final tree has an expanded node follows from
`k + 1 ≤ n` (`expanded_nonempty`): the root, the only leaf until it is expanded, is evaluated at
most `k` times before its expansion. Depths and indices are counted from `0`, as in
`HierarchicalPartition`, and the definition takes any type `𝒳`. -/
def IsRun (P : HierarchicalPartition X K) (k H n : ℕ) (δ : ℝ) (τ : TieRule K) (y : ℕ → I)
    (acts : List (Action K)) (x : X) : Prop :=
  let b : List (Node K) → Node K → EReal := fun ev a ↦
    if (evalsAt P ev (point P a)).card = 0 then ⊤
    else (((∑ j ∈ evalsAt P ev (point P a), (y j : ℝ)) / (evalsAt P ev (point P a)).card +
      Real.rpow (Real.log (n * k / δ) / (2 * (evalsAt P ev (point P a)).card)) (1 / 2) : ℝ) :
        EReal)
  1 ≤ k ∧ k + 1 ≤ n ∧ n ≤ k * (centersUpTo P H).card ∧ 0 < δ ∧ δ < 1 ∧
    ∃ L, (state P k H τ b L).evals.length = n ∧ (∀ j < L, (state P k H τ b j).evals.length < n) ∧
      acts = actions P k H τ b L ∧ (expanded (state P k H τ b L).tree).Nonempty ∧
      x = point P (τ.argmax (expanded (state P k H τ b L).tree) fun a ↦
        (∑ j ∈ evalsAt P (state P k H τ b L).evals (point P a), (y j : ℝ)) /
          (evalsAt P (state P k H τ b L).evals (point P a)).card)

/-! ### Properties of the runs -/

/- `IsRun` with the b-values `bValue` and the averages `mean`. -/
theorem isRun_iff {P : HierarchicalPartition X K} {k H n : ℕ} {δ : ℝ} {τ : TieRule K}
    {y : ℕ → I} {acts : List (Action K)} {x : X} :
    IsRun P k H n δ τ y acts x ↔
      1 ≤ k ∧ k + 1 ≤ n ∧ n ≤ k * (centersUpTo P H).card ∧ 0 < δ ∧ δ < 1 ∧
        ∃ L, (state P k H τ (bValue P k n δ y) L).evals.length = n ∧
          (∀ j < L, (state P k H τ (bValue P k n δ y) j).evals.length < n) ∧
          acts = actions P k H τ (bValue P k n δ y) L ∧
          (expanded (state P k H τ (bValue P k n δ y) L).tree).Nonempty ∧
          x = point P (τ.argmax (expanded (state P k H τ (bValue P k n δ y) L).tree) fun a ↦
            mean P (state P k H τ (bValue P k n δ y) L).evals y (point P a)) :=
  Iff.rfl

/- Given the rewards and the rule to break ties, StoSOO has at most one run. -/
theorem IsRun.unique {P : HierarchicalPartition X K} {k H n : ℕ} {δ : ℝ} {τ : TieRule K}
    {y : ℕ → I} {acts acts' : List (Action K)} {x x' : X} (h : IsRun P k H n δ τ y acts x)
    (h' : IsRun P k H n δ τ y acts' x') : acts = acts' ∧ x = x' := by
  obtain ⟨-, -, -, -, -, L, hL, hlt, rfl, -, rfl⟩ := isRun_iff.1 h
  obtain ⟨-, -, -, -, -, L', hL', hlt', rfl, -, rfl⟩ := isRun_iff.1 h'
  obtain rfl : L = L' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hL (hlt' L h).ne
    · exact absurd hL' (hlt L' h).ne
  exact ⟨rfl, rfl⟩

theorem coe_union_image_child (T : Finset (Node K)) (a : Node K) :
    ((T ∪ univ.image a.child : Finset (Node K)) : Set (Node K)) = expand (T : Set (Node K)) a := by
  ext m
  simp [expand, eq_comm]

/- The tree of StoSOO is an exploration tree at every step. -/
theorem isExplorationTree_tree (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) (j : ℕ) :
    IsExplorationTree ((state P k H τ b j).tree : Set (Node K)) := by
  induction j with
  | zero => exact ⟨0, by simpa [state, init] using IsExplorationTreeAfter.root⟩
  | succ j ih =>
    obtain ⟨m, hm⟩ := ih
    simp only [state, step]
    split_ifs with h1 h2 h3 h4
    · exact ⟨m, hm⟩
    · exact ⟨m, hm⟩
    · refine ⟨m + 1, ?_⟩
      rw [coe_union_image_child]
      exact hm.expand (mem_leaves.1 (τ.argmax_mem h2 _)).2
    · exact ⟨m, hm⟩
    · exact ⟨m, hm⟩

theorem tree_subset_step (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) (s : State K) : s.tree ⊆ (step P k H τ b s).1.tree := by
  unfold step
  split_ifs
  · exact subset_refl _
  · exact subset_refl _
  · exact subset_union_left
  · exact subset_refl _
  · exact subset_refl _

theorem tree_mono (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) {j j' : ℕ} (h : j ≤ j') :
    (state P k H τ b j).tree ⊆ (state P k H τ b j').tree := by
  induction h with
  | refl => exact subset_refl _
  | step _ ih => exact ih.trans (tree_subset_step P k H τ b _)

/- A step evaluates nothing, or the center of a leaf of the current depth where the count is less
than `k`. -/
theorem step_evals (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) (s : State K) :
    (step P k H τ b s).1.evals = s.evals ∨ ∃ a ∈ leaves s.tree s.level,
      count P s.evals (point P a) < k ∧ (step P k H τ b s).1.evals = s.evals ++ [a] := by
  unfold step
  split_ifs with h1 h2 h3 h4
  · exact Or.inl rfl
  · exact Or.inr ⟨_, τ.argmax_mem h2 _, h4, rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

theorem count_root_eq_length (P : HierarchicalPartition X K) :
    ∀ ev : List (Node K), (∀ a ∈ ev, a = Node.root) →
      count P ev (point P Node.root) = ev.length
  | [], _ => count_nil P _
  | a :: ev, h => by
    rw [count_cons, count_root_eq_length P ev fun c hc ↦ h c (List.mem_cons_of_mem a hc),
      h a List.mem_cons_self, List.length_cons, Nat.add_comm]
    simp

/- While the tree is `{(0, 0)}`, StoSOO evaluates only the center of the root, at most `k`
times. -/
theorem evals_of_tree_eq_root (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) :
    ∀ j, (state P k H τ b j).tree = {Node.root} →
      (∀ a ∈ (state P k H τ b j).evals, a = Node.root) ∧ (state P k H τ b j).evals.length ≤ k
  | 0, _ => by simp [state, init]
  | j + 1, hT => by
    have hj : (state P k H τ b j).tree = {Node.root} := by
      refine subset_antisymm (hT ▸ tree_mono P k H τ b (Nat.le_succ j)) ?_
      exact singleton_subset_iff.2 (mem_coe.1 (isExplorationTree_tree P k H τ b j).root_mem)
    obtain ⟨hall, hlen⟩ := evals_of_tree_eq_root P k H τ b j hj
    rw [state_succ]
    rcases step_evals P k H τ b (state P k H τ b j) with he | ⟨a, ha, hc, he⟩
    · rw [he]
      exact ⟨hall, hlen⟩
    · have har : a = Node.root := by
        have := (mem_filter.1 ha).1
        rwa [hj, mem_singleton] at this
      subst har
      rw [count_root_eq_length P _ hall] at hc
      rw [he, List.length_append, List.length_singleton]
      refine ⟨fun c hc' ↦ ?_, hc⟩
      rcases List.mem_append.1 hc' with hc' | hc'
      · exact hall c hc'
      · exact List.mem_singleton.1 hc'

theorem eq_root_of_isExplorationTreeAfter_zero {T : Set (Node K)}
    (h : IsExplorationTreeAfter 0 T) : T = {Node.root} := by
  generalize h0 : (0 : ℕ) = t at h
  cases h with
  | root => rfl
  | expand => omega

/- After `k + 1` evaluations the tree of StoSOO has an expanded node: the root, the only leaf until
it is expanded, is evaluated at most `k` times before. So the condition of `IsRun` that the final
tree has an expanded node follows from `k + 1 ≤ n`. -/
theorem expanded_nonempty (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) (L : ℕ)
    (h : k + 1 ≤ (state P k H τ b L).evals.length) :
    (expanded (state P k H τ b L).tree).Nonempty := by
  obtain ⟨t, ht⟩ := isExplorationTree_tree P k H τ b L
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · have hT : (state P k H τ b L).tree = {Node.root} := by
      rw [← coe_inj, coe_singleton]
      exact eq_root_of_isExplorationTreeAfter_zero ht
    have := (evals_of_tree_eq_root P k H τ b L hT).2
    omega
  · obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero
      ((ht.ncard_expandedNodes P.branching_pos).symm ▸ htpos.ne')
    exact ⟨a, mem_expanded.2 ha⟩


/-! ### Confidence widths and accurate estimates -/

/- The confidence width `(log (n k / δ) / (2 u)) ^ (1/2)`, a real power, of an average of `u`
rewards: the term that `bValue` adds to the average at a point with `u ≥ 1` evaluations. -/
noncomputable def width (k n : ℕ) (δ : ℝ) (u : ℕ) : ℝ :=
  Real.rpow (Real.log (n * k / δ) / (2 * u)) (1 / 2)

/- The width `ε = (log (n k / δ) / (2 k)) ^ (1/2)` of an average of `k` rewards, the one at the
center of an expanded node. -/
noncomputable def eps (k n : ℕ) (δ : ℝ) : ℝ := width k n δ k

/- The width is the square root `√(log (n k / δ) / (2 u))`, for all `k`, `n`, `δ` and `u`. -/
theorem width_eq_sqrt (k n : ℕ) (δ : ℝ) (u : ℕ) :
    width k n δ u = √(Real.log (n * k / δ) / (2 * u)) := by
  rw [width, Real.rpow_eq_pow, ← Real.sqrt_eq_rpow]

theorem width_nonneg (k n : ℕ) (δ : ℝ) (u : ℕ) : 0 ≤ width k n δ u := by
  rw [width_eq_sqrt]
  exact Real.sqrt_nonneg _

/- The b-value of a node whose center has been evaluated is the average there plus the width of
its count. -/
theorem bValue_eq_of_count_ne_zero {P : HierarchicalPartition X K} {k n : ℕ} {δ : ℝ} {y : ℕ → I}
    {ev : List (Node K)} {a : Node K} (h : count P ev (point P a) ≠ 0) :
    bValue P k n δ y ev a =
      ((mean P ev y (point P a) + width k n δ (count P ev (point P a)) : ℝ) : EReal) := by
  simp only [bValue, h, ↓reduceIte, width]

/- The estimates after the evaluations at the nodes of the list `ev`, with rewards `y`, are
accurate for a function `f : X → ℝ`, with the parameters `k`, `n` and `δ` of the widths: at every
point `x` evaluated at least once, the average of the rewards there is within the width of its
count of `f x`. -/
def Accurate (P : HierarchicalPartition X K) (k n : ℕ) (δ : ℝ) (f : X → ℝ) (y : ℕ → I)
    (ev : List (Node K)) : Prop :=
  ∀ x, count P ev x ≠ 0 → |mean P ev y x - f x| ≤ width k n δ (count P ev x)

open Classical in
/- The count at a point is the number of nodes of the list whose center is that point. -/
theorem count_eq_countP (P : HierarchicalPartition X K) (ev : List (Node K)) (x : X) :
    count P ev x = ev.countP fun a ↦ point P a = x := by
  induction ev with
  | nil => simp [count_nil]
  | cons a ev ih =>
    rw [count_cons, ih, List.countP_cons, Nat.add_comm]
    simp only [decide_eq_true_eq]

open Classical in
theorem count_append_singleton (P : HierarchicalPartition X K) (ev : List (Node K)) (a : Node K)
    (x : X) : count P (ev ++ [a]) x = count P ev x + if point P a = x then 1 else 0 := by
  simp only [count_eq_countP, List.countP_append, List.countP_singleton, decide_eq_true_eq]

open Classical in
theorem count_append (P : HierarchicalPartition X K) (ev ev' : List (Node K)) (x : X) :
    count P (ev ++ ev') x = count P ev x + count P ev' x := by
  simp only [count_eq_countP, List.countP_append]

theorem count_eq_zero_of_forall (P : HierarchicalPartition X K) {ev : List (Node K)} {x : X}
    (h : ∀ a ∈ ev, point P a ≠ x) : count P ev x = 0 := by
  classical
  rw [count_eq_countP, List.countP_eq_zero]
  simpa using h

theorem count_le_of_prefix (P : HierarchicalPartition X K) {ev ev' : List (Node K)}
    (h : ev <+: ev') (x : X) : count P ev x ≤ count P ev' x := by
  obtain ⟨t, rfl⟩ := h
  rw [count_append]
  exact Nat.le_add_right _ _

/-! ### Sweeps -/

/- Past the last depth `top` of a sweep, a step starts a new sweep: the level `0`, the largest
depth `min (depth T) H` for the current tree `T`, `v_max = 0`, and no action. -/
theorem step_of_top_lt (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) {s : State K} (h : s.top < s.level) :
    step P k H τ b s = (⟨s.tree, 0, min (depth (s.tree : Set (Node K))) H, 0, s.evals⟩, none) := by
  simp only [step, h, ↓reduceIte]

/- At a depth `level ≤ top`, a step moves to the next depth and keeps the largest depth `top`. -/
theorem step_level_top (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) {s : State K} (h : s.level ≤ s.top) :
    (step P k H τ b s).1.level = s.level + 1 ∧ (step P k H τ b s).1.top = s.top := by
  unfold step
  simp only [not_lt.2 h, ↓reduceIte]
  split_ifs <;> exact ⟨rfl, rfl⟩

/- The steps at which the sweeps of StoSOO start: the step `0`, and, after the start `j` of a
sweep, the step `j + top + 2`, with `top` the largest depth of that sweep. -/
noncomputable def sweepStart (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) : ℕ → ℕ
  | 0 => 0
  | s + 1 => sweepStart P k H τ b s + (state P k H τ b (sweepStart P k H τ b s)).top + 2

/- In a sweep that starts at the step `j`, where the level is `0`, the level after `i` more steps
is `i`, and the largest depth is that of the start, for every `i ≤ top + 1`. -/
theorem state_add_of_level_eq_zero (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) {j : ℕ} (hj : (state P k H τ b j).level = 0) :
    ∀ i ≤ (state P k H τ b j).top + 1, (state P k H τ b (j + i)).level = i ∧
      (state P k H τ b (j + i)).top = (state P k H τ b j).top
  | 0, _ => ⟨hj, rfl⟩
  | i + 1, hi => by
    obtain ⟨h1, h2⟩ := state_add_of_level_eq_zero P k H τ b hj i (by omega)
    rw [← add_assoc, state_succ]
    obtain ⟨h3, h4⟩ := step_level_top P k H τ b (s := state P k H τ b (j + i)) (by omega)
    exact ⟨by rw [h3, h1], by rw [h4, h2]⟩

/- In a sweep that starts at the step `j`, where the level is `0`, the step `j + top + 1` starts
the next sweep: at the step `j + top + 2`, the level is `0`, `v_max = 0`, the largest depth is
`min (depth T) H` for the tree `T`, and the tree and the evaluations are those of the step
`j + top + 1`. -/
theorem state_add_top_add_two (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) {j : ℕ} (hj : (state P k H τ b j).level = 0) :
    state P k H τ b (j + (state P k H τ b j).top + 2) =
      ⟨(state P k H τ b (j + (state P k H τ b j).top + 1)).tree, 0,
        min (depth ((state P k H τ b (j + (state P k H τ b j).top + 1)).tree : Set (Node K))) H, 0,
        (state P k H τ b (j + (state P k H τ b j).top + 1)).evals⟩ := by
  obtain ⟨h1, h2⟩ := state_add_of_level_eq_zero P k H τ b hj ((state P k H τ b j).top + 1) le_rfl
  rw [← add_assoc] at h1 h2
  rw [show j + (state P k H τ b j).top + 2 = j + (state P k H τ b j).top + 1 + 1 by omega,
    state_succ, step_of_top_lt P k H τ b (by omega)]

/- A sweep starts at the level `0`. -/
theorem level_sweepStart (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) :
    ∀ s, (state P k H τ b (sweepStart P k H τ b s)).level = 0
  | 0 => rfl
  | s + 1 => by
    rw [sweepStart, state_add_top_add_two P k H τ b (level_sweepStart P k H τ b s)]

theorem lt_sweepStart_succ (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) (s : ℕ) :
    sweepStart P k H τ b s < sweepStart P k H τ b (s + 1) := by
  rw [sweepStart]
  omega


/-! ### Invariants of the steps -/

/- A step depends on the b-values only at the leaves of the current depth, and only when the
current depth is at most the largest depth of the sweep. -/
theorem step_congr (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    {b b' : List (Node K) → Node K → EReal} (s : State K)
    (h : s.level ≤ s.top → ∀ a ∈ leaves s.tree s.level, b s.evals a = b' s.evals a) :
    step P k H τ b s = step P k H τ b' s := by
  by_cases htop : s.top < s.level
  · simp only [step, htop, ↓reduceIte]
  · have h' := h (not_lt.1 htop)
    have harg := τ.argmax_congr h'
    by_cases hne : (leaves s.tree s.level).Nonempty
    · have hb := h' _ (τ.argmax_mem hne (b s.evals))
      simp only [step, htop, hne, ↓reduceIte, ← harg, hb]
    · simp only [step, htop, hne, ↓reduceIte]

theorem evals_prefix_step (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) (s : State K) :
    s.evals <+: (step P k H τ b s).1.evals := by
  rcases step_evals P k H τ b s with he | ⟨a, -, -, he⟩
  · rw [he]
  · rw [he]
    exact List.prefix_append _ _

theorem evals_prefix_state (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) {j j' : ℕ} (h : j ≤ j') :
    (state P k H τ b j).evals <+: (state P k H τ b j').evals := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (evals_prefix_step P k H τ b _)

theorem top_le_state (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) : ∀ j, (state P k H τ b j).top ≤ H
  | 0 => by simp [state, init]
  | j + 1 => by
    have ih := top_le_state P k H τ b j
    rw [state_succ]
    unfold step
    split_ifs <;> simp [ih]

/- The count at every point stays at most `k`. -/
theorem count_le_state (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) : ∀ j x, count P (state P k H τ b j).evals x ≤ k
  | 0, x => by simp [state, init, count_nil]
  | j + 1, x => by
    have ih := count_le_state P k H τ b j
    rw [state_succ]
    rcases step_evals P k H τ b (state P k H τ b j) with he | ⟨a, -, ha, he⟩
    · rw [he]
      exact ih x
    · classical
      rw [he, count_append_singleton]
      by_cases hx : point P a = x
      · subst hx
        simp only [↓reduceIte]
        omega
      · simp only [hx, ↓reduceIte, Nat.add_zero]
        exact ih x

/- From a state whose largest depth `top` of the sweep is at most `H`, a step evaluates nothing, or
the center of a node of depth at most `H`. -/
theorem step_evals_depth (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) (s : State K) (hs : s.top ≤ H) :
    (step P k H τ b s).1.evals = s.evals ∨ ∃ a : Node K, a.1 ≤ H ∧
      (step P k H τ b s).1.evals = s.evals ++ [a] := by
  unfold step
  split_ifs with h1 h2 h3 h4
  · exact Or.inl rfl
  · refine Or.inr ⟨_, ?_, rfl⟩
    have := (mem_filter.1 (τ.argmax_mem h2 (b s.evals))).2.1
    omega
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/- StoSOO evaluates only centers of nodes of depth at most `H`. -/
theorem fst_le_of_mem_evals (P : HierarchicalPartition X K) (k H : ℕ) (τ : TieRule K)
    (b : List (Node K) → Node K → EReal) : ∀ j, ∀ a ∈ (state P k H τ b j).evals, a.1 ≤ H
  | 0 => by simp [state, init]
  | j + 1 => by
    have ih := fst_le_of_mem_evals P k H τ b j
    rw [state_succ]
    rcases step_evals_depth P k H τ b _ (top_le_state P k H τ b j) with he | ⟨a, ha, he⟩
    · rw [he]
      exact ih
    · rw [he]
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact ih c hc
      · rw [List.mem_singleton.1 hc]
        exact ha

end StoSOO

end Cslib.MachineLearning.OptimisticOptimization
