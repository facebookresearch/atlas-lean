/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.StoSOODepth
public import CSLibExtTest.MachineLearning.OptimisticOptimization.NearOptimalCellsTests

/-!
# Tests for the depth reached by StoSOO along an optimal branch

The hypotheses of the depth lemma, exercised abstractly.
* Shared centers: when the centers of the nodes of depth at most `H - 1` are distinct, the
  hypothesis on shared centers holds with `m = 1`. In the partition of the one-point type with
  branching factor `1` (the fixture of the tests of the near-optimal cells), all `H` nodes of depth
  at most `H - 1` have the same center, so `m = H` is the least possible value there.
* Accurate estimates: rewards equal to the values of `f` at the evaluated points make the estimates
  accurate for `f`, for every list of evaluations.
* Together: for such rewards and distinct centers, the depth lemma holds under `4 K H ≤ k` and
  `2 ε (K H) ^ (1/2) ≤ w h`, with no hypothesis on the estimates.
* The depth `h = 0`: the sum is empty, and the condition on `t` reads `t > 2 (k + H)`.

The widths and the sweep indices on concrete inputs.
* For `k = 2`, `n = 3` and `δ = 6 e^{-4}`, `log (n k / δ) = 4`: the widths at the counts `1` and
  `2` are `√2` and `1`, and `ε = 1`.
* For a partition with branching factor `2` whose child `(1, 0)` has a center other than the
  root's, with `k = H = 1`, StoSOO's b-values and every rule to break ties: the first four sweeps
  start at the steps `0, 2, 4, 7`, and the first two sweeps after the expansion of the root at the
  steps `4, 7`. The step `5`, the first evaluation at a child of the root, of b-value `+∞`, is a
  good action for `h = 1`, while the step `3`, which starts a new sweep, is not.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOODepthTests

open Finset unitInterval Cslib.MachineLearning.OptimisticOptimization
open Cslib.MachineLearning.OptimisticOptimization.StoSOO
open CSLibExtTest.MachineLearning.OptimisticOptimization.NearOptimalCellsTests

variable {X : Type*} {K : ℕ}

open Classical in
/-- If the centers of the nodes of depth at most `H - 1` are distinct, at most one of these nodes
has a given center. -/
theorem card_filter_point_le_one {P : HierarchicalPartition X K} {H : ℕ}
    (hP : Set.InjOn (point P) (nodesUpTo K (H - 1) : Set (Node K))) (x : X) :
    ((nodesUpTo K (H - 1)).filter fun a ↦ point P a = x).card ≤ 1 := by
  refine card_le_one.2 fun a ha b hb ↦ ?_
  obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
  obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
  exact hP (mem_coe.2 ha1) (mem_coe.2 hb1) (ha2.trans hb2.symm)

open Classical in
/-- In the partition of the one-point type with branching factor `1`, the `H ≥ 1` nodes of depth
at most `H - 1` all have the same center. -/
theorem card_filter_point_unit {H : ℕ} (hH : 1 ≤ H) :
    ((nodesUpTo 1 (H - 1)).filter fun a ↦ point unitPartition a = ()).card = H := by
  simp [nodesUpTo, card_sigma, Nat.sub_add_cancel hH]

/-- Rewards equal to the values of `f` at the evaluated points make the estimates accurate for `f`,
for every list `ev` of evaluations and all parameters `k`, `n` and `δ`. -/
theorem accurate_of_forall_eq {P : HierarchicalPartition X K} {k n : ℕ} {δ : ℝ} {f : X → ℝ}
    {y : ℕ → I} {ev : List (Node K)}
    (hy : ∀ i : Fin ev.length, (y i : ℝ) = f (point P ev[i])) : Accurate P k n δ f y ev := by
  classical
  intro x hx
  have hsum : ∑ j ∈ evalsAt P ev x, (y j : ℝ) = ∑ _j ∈ evalsAt P ev x, f x := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [hy j, (mem_filter.1 hj).2]
  have hmean : mean P ev y x = f x := by
    have hc : (count P ev x : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hx
    rw [mean, hsum, sum_const, nsmul_eq_mul]
    change ((evalsAt P ev x).card : ℝ) * f x / (count P ev x) = f x
    rw [show ((evalsAt P ev x).card : ℝ) = count P ev x from rfl]
    field_simp
  rw [hmean, sub_self, abs_zero]
  exact width_nonneg _ _ _ _

open Classical in
/-- **Depth reached by StoSOO for exact rewards and distinct centers.** For a run of StoSOO whose
rewards are the values of `f` at the evaluated points, on a partition whose nodes of depth at most
`H - 1` have distinct centers, the depth lemma holds with `m = 1` and no hypothesis on the
estimates. -/
theorem exists_expanded_of_forall_eq {P : HierarchicalPartition X K} {ℓ : SemiMetric X}
    {f : X → ℝ} {xstar : X} (hf : ∀ x, f x ≤ f xstar ∧ f xstar - f x ≤ ℓ x xstar) {w : ℕ → ℝ}
    (hw : P.BoundsDiameters ℓ w) {k H n : ℕ} {δ : ℝ} {τ : TieRule K} {y : ℕ → I}
    {acts : List (Action K)} {xr : X} (hrun : IsRun P k H n δ τ y acts xr)
    (hP : Set.InjOn (point P) (nodesUpTo K (H - 1) : Set (Node K))) (hk : 4 * K * H ≤ k)
    (hy : ∀ j, ∀ i : Fin (state P k H τ (bValue P k n δ y) j).evals.length,
      (y i : ℝ) = f (point P (state P k H τ (bValue P k n δ y) j).evals[i]))
    {h t : ℕ} (hh : h ≤ H) (hwh : 2 * eps k n δ * Real.rpow (K * H) (1 / 2) ≤ w h)
    (htn : t ≤ n)
    (ht : 2 * (k + H) + 2 * k * H * ∑ l ∈ Icc 1 h,
      (univ.filter fun i : Fin (K ^ l) ↦ f xstar ≤ f (P.center l i) + 3 * w l).card < t) :
    ∃ j, (state P k H τ (bValue P k n δ y) j).evals.length < t ∧
      ∃ a ∈ expanded (state P k H τ (bValue P k n δ y) j).tree,
        xstar ∈ P.cell a.1 a.2 ∧ h ≤ a.1 :=
  hrun.exists_expanded_mem_cell_le_fst hf hw (m := 1) (card_filter_point_le_one hP)
    (by simpa using hk) (fun j _ ↦ accurate_of_forall_eq (hy j)) hh (by simpa using hwh) htn ht

open Classical in
/-- At the depth `h = 0` the sum is empty: once `t > 2 (k + H)`, the run expands a node whose
cell contains `x*` before its evaluation number `t`. -/
example {P : HierarchicalPartition X K} {ℓ : SemiMetric X} {f : X → ℝ} {xstar : X}
    (hf : ∀ x, f x ≤ f xstar ∧ f xstar - f x ≤ ℓ x xstar) {w : ℕ → ℝ}
    (hw : P.BoundsDiameters ℓ w) {k H n m : ℕ} {δ : ℝ} {τ : TieRule K} {y : ℕ → I}
    {acts : List (Action K)} {xr : X} (hrun : IsRun P k H n δ τ y acts xr)
    (hm : ∀ x, ((nodesUpTo K (H - 1)).filter fun a ↦ point P a = x).card ≤ m)
    (hk : 4 * K * H * m ≤ k)
    (hacc : ∀ j, (state P k H τ (bValue P k n δ y) j).evals.length ≤ n →
      Accurate P k n δ f y (state P k H τ (bValue P k n δ y) j).evals)
    (hwh : 2 * eps k n δ * Real.rpow (K * H * m) (1 / 2) ≤ w 0) {t : ℕ} (htn : t ≤ n)
    (ht : 2 * (k + H) < t) :
    ∃ j, (state P k H τ (bValue P k n δ y) j).evals.length < t ∧
      ∃ a ∈ expanded (state P k H τ (bValue P k n δ y) j).tree, xstar ∈ P.cell a.1 a.2 := by
  obtain ⟨j, hj, a, ha, hx, -⟩ := hrun.exists_expanded_mem_cell_le_fst hf hw hm hk hacc
    (Nat.zero_le H) hwh htn (by simpa using ht)
  exact ⟨j, hj, a, ha, hx⟩

/-! ### Widths -/

/-- For `n = 3`, `k = 2` and `δ = 6 e^{-4}`, `log (n k / δ) = 4`. -/
theorem log_three_mul_two_div :
    Real.log (((3 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / (6 * Real.exp (-4))) = 4 := by
  have h : ((3 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) / (6 * Real.exp (-4)) = Real.exp 4 := by
    rw [Real.exp_neg]
    push_cast
    field_simp
    norm_num
  rw [h, Real.log_exp]

/-- The width at the count `1` is `√2`. -/
example : width 2 3 (6 * Real.exp (-4)) 1 = √2 := by
  rw [width_eq_sqrt, log_three_mul_two_div]
  norm_num

/-- The width at the count `2` is `1`. -/
example : width 2 3 (6 * Real.exp (-4)) 2 = 1 := by
  rw [width_eq_sqrt, log_three_mul_two_div]
  norm_num

/-- `ε`, the width at the count `k = 2`, is `1`. -/
example : eps 2 3 (6 * Real.exp (-4)) = 1 := by
  rw [eps, width_eq_sqrt, log_three_mul_two_div]
  norm_num

/-! ### Sweeps of a run with `k = H = 1` -/

section Sweeps

variable (P : HierarchicalPartition X 2) (n : ℕ) (δ : ℝ) (τ : TieRule 2) (y : ℕ → I)

/-- The tree after the expansion of the root. -/
abbrev rootTree : Finset (Node 2) := {Node.root} ∪ univ.image Node.root.child

theorem child_mem_rootTree (c : Fin 2) : Node.root.child c ∈ rootTree :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ c))

/-- After `3` steps the root is expanded and a new sweep is due. -/
theorem state_three : state P 1 1 τ (bValue P 1 n δ y) 3 =
    ⟨rootTree, 1, 0, bValue P 1 n δ y [Node.root] Node.root, [Node.root]⟩ :=
  state_two_mul_add_one P 1 1 n δ τ y le_rfl

/-- After `4` steps a sweep starts, with largest depth `1`. -/
theorem state_four : state P 1 1 τ (bValue P 1 n δ y) 4 = ⟨rootTree, 0, 1, 0, [Node.root]⟩ := by
  rw [show 4 = 3 + 1 by rfl, state_succ, state_three, step_of_top_lt _ _ _ _ _ (by simp)]
  have hd : min (depth ((rootTree : Finset (Node 2)) : Set (Node 2))) 1 = 1 := by
    refine le_antisymm (min_le_right _ _) (le_min ?_ le_rfl)
    exact le_depth (rootTree : Finset (Node 2)).finite_toSet (mem_coe.2 (child_mem_rootTree 0))
  rw [hd]

/-- After `5` steps the sweep is at the depth `1`: the step `4` finds no leaf of depth `0`. -/
theorem state_five : state P 1 1 τ (bValue P 1 n δ y) 5 = ⟨rootTree, 1, 1, 0, [Node.root]⟩ := by
  rw [show 5 = 4 + 1 by rfl, state_succ, state_four,
    step_of_not_acts _ _ _ _ _ (by simp) fun ha ↦ ?_]
  have := ha.2.1
  change (leaves rootTree 0).Nonempty at this
  rw [leaves_zero_eq_empty (child_mem_rootTree 0)] at this
  exact not_nonempty_empty this

/-- The first four sweeps start at the steps `0, 2, 4, 7`. -/
example : (List.range 4).map (sweepStart P 1 1 τ (bValue P 1 n δ y)) = [0, 2, 4, 7] := by
  have h0 : (state P 1 1 τ (bValue P 1 n δ y) 0).top = 0 := by
    simp [state, init, depth_singleton_root']
  have h2 : (state P 1 1 τ (bValue P 1 n δ y) 2).top = 0 := by
    rw [state_two_mul P 1 1 n δ τ y le_rfl 1 le_rfl]
  have h4 : (state P 1 1 τ (bValue P 1 n δ y) 4).top = 1 := by rw [state_four]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  have s1 : sweepStart P 1 1 τ (bValue P 1 n δ y) 1 = 2 := by
    rw [sweepStart, sweepStart, h0]
  have s2 : sweepStart P 1 1 τ (bValue P 1 n δ y) 2 = 4 := by
    rw [sweepStart, s1, h2]
  have s3 : sweepStart P 1 1 τ (bValue P 1 n δ y) 3 = 7 := by
    rw [sweepStart, s2, h4]
  rw [s1, s2, s3]
  rfl

/-- The first two sweeps after the expansion of the root start at the steps `4, 7`. -/
example : rootSweep P 1 1 τ (bValue P 1 n δ y) 0 = 4 ∧
    rootSweep P 1 1 τ (bValue P 1 n δ y) 1 = 7 := by
  refine ⟨rfl, ?_⟩
  rw [rootSweep, rootSweep]
  rw [show 2 * 1 + 2 = 4 by rfl, state_four]
  rfl

/-- The step `5`, the first evaluation at a child of the root, is a good action for `h = 1`, for
every `f`, `x*` and `w`, when the child `(1, 0)` has a center other than the root's. -/
example (h₀ : point P Node.root ≠ point P (Node.root.child 0)) (f : X → ℝ) (xstar : X)
    (w : ℕ → ℝ) : IsGood P 1 1 τ (bValue P 1 n δ y) f xstar w 1 5 := by
  have hleaf : Node.root.child 0 ∈ leaves (rootTree : Finset (Node 2)) 1 := by
    rw [mem_leaves]
    refine ⟨rfl, mem_coe.2 (child_mem_rootTree 0), fun c hc ↦ ?_⟩
    rcases mem_union.1 (mem_coe.1 hc) with h | h
    · exact Node.child_ne_root _ _ (mem_singleton.1 h)
    · obtain ⟨c', -, he⟩ := mem_image.1 h
      have := congrArg Sigma.fst he
      simp [Node.root] at this
  have hb : bValue P 1 n δ y [Node.root] (Node.root.child 0) = ⊤ := by
    refine bValue_of_count_eq_zero ?_
    rw [count_eq_countP, List.countP_eq_zero]
    intro a ha
    rw [List.mem_singleton.1 ha]
    simpa using h₀
  have hpick : bValue P 1 n δ y [Node.root]
      (pick τ (bValue P 1 n δ y) ⟨rootTree, 1, 1, 0, [Node.root]⟩) = ⊤ :=
    top_le_iff.1 (hb ▸ τ.le_argmax (bValue P 1 n δ y [Node.root]) hleaf)
  have hmem : pick τ (bValue P 1 n δ y) ⟨rootTree, 1, 1, 0, [Node.root]⟩ ∈
      leaves (rootTree : Finset (Node 2)) 1 := τ.argmax_mem ⟨_, hleaf⟩ _
  have hd := (mem_leaves.1 hmem).1
  rw [IsGood, state_five]
  refine ⟨⟨le_rfl, ⟨_, hleaf⟩, bValue_nonneg _ _ _ _ _ _ _⟩, by omega, by omega, ?_⟩
  change _ ≤ bValue P 1 n δ y [Node.root]
    (pick τ (bValue P 1 n δ y) ⟨rootTree, 1, 1, 0, [Node.root]⟩)
  rw [hpick]
  exact le_top

/-- The step `3`, which starts a new sweep, is no good action. -/
example (f : X → ℝ) (xstar : X) (w : ℕ → ℝ) (h : ℕ) :
    ¬ IsGood P 1 1 τ (bValue P 1 n δ y) f xstar w h 3 := by
  rw [IsGood, state_three]
  rintro ⟨⟨hl, -⟩, -⟩
  exact absurd hl (by simp)

end Sweeps

end CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOODepthTests
