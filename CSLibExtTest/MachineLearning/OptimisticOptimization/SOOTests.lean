/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.SOO
import CSLibExtTest.MachineLearning.OptimisticOptimization.HierarchicalPartitionTests
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# SOO tests

A run of SOO worked by hand on the dyadic partition of `[0, 1)` (`K = 2`), for the identity
`f(x) = x`, the constant depth function `1` and the budget `3`. Sweep 1 has
`h_top = min(0, 1) = 0` and expands the root. Sweep 2 has `h_top = min(1, 1) = 1`: depth `0` has no
leaf, and at depth `1` it expands `(1, 1)`, whose center lies in `[1/2, 1)`, rather than `(1, 0)`,
whose center lies in `[0, 1/2)`. Sweep 3 has `h_top = min(2, 1) = 1`: depth `0` has no leaf, and at
depth `1` it expands `(1, 0)`, the only leaf left; this is the third expansion, so the run stops.
Every run with these parameters makes these three expansions. The centers are used only through
their cells, so the returned point is shown to be at least `3/4`, the left end of the cell of the
node `(2, 3)` of the final tree. Also: once the budget is reached, a sweep stops at once, and no
sweep ends after the budget; with budget `0` a run returns the root; in every run with budget at
least `1`, the first expanded node is the root; and within a sweep the expanded nodes have
increasing depths, at most `h_top`, and nondecreasing values.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.SOOTests

open Set Cslib.MachineLearning.OptimisticOptimization
open Cslib.MachineLearning.OptimisticOptimization.Node
open Cslib.MachineLearning.OptimisticOptimization.HierarchicalPartition
open CSLibExtTest.MachineLearning.OptimisticOptimization

/-- The function to maximize: the identity of `[0, 1)`. -/
abbrev idIco : Ico (0 : ℝ) 1 → ℝ := Subtype.val

/-- The center of the dyadic cell `(h, i)` lies in `[i 2^{-h}, (i + 1) 2^{-h})`. -/
theorem center_mem_Ico (h : ℕ) (i : Fin (2 ^ h)) :
    (i : ℝ) / 2 ^ h ≤ idIco (dyadic.center h i) ∧ idIco (dyadic.center h i) < (i + 1) / 2 ^ h := by
  have := dyadic.center_mem h i
  rwa [dyadic_cell, mem_preimage, mem_Ico] at this

/-! ## A run with budget `3` and the constant depth function `1` -/

/-- The nodes that the run expands: the root, then `(1, 1)`, then `(1, 0)`. -/
def e : ℕ → Node 2
  | 0 => root
  | 1 => root.child 1
  | _ => root.child 0

/-- The child `1` of `(1, 1)` is the node `(2, 3)`. -/
example : ((root.child 1).child 1 : Node 2) = ⟨2, 3⟩ := rfl

theorem mem_T₁ {m : Node 2} : m ∈ expansionTrees e 1 ↔ m = root ∨ ∃ k, root.child k = m := by
  simp only [expansionTrees_succ, expansionTrees_zero, mem_expand, mem_singleton_iff]
  rfl

theorem mem_T₂ {m : Node 2} :
    m ∈ expansionTrees e 2 ↔ m ∈ expansionTrees e 1 ∨ ∃ k, (root.child 1).child k = m :=
  mem_expand

theorem mem_T₃ {m : Node 2} :
    m ∈ expansionTrees e 3 ↔ m ∈ expansionTrees e 2 ∨ ∃ k, (root.child 0).child k = m :=
  mem_expand

/-- The root is not a leaf once it is expanded. -/
theorem not_isLeaf_root {t : ℕ} (ht : 1 ≤ t) : ¬ IsLeaf (expansionTrees e t) root := fun h ↦
  h.2 0 (expansionTrees_mono e ht (mem_T₁.2 (Or.inr ⟨0, rfl⟩)))

/-- A child of `(1, 1)` is neither the root nor a child of the root. -/
theorem child_one_child_ne {k : Fin 2} {m : Node 2} (hm : m ∈ expansionTrees e 1) :
    (root.child 1).child k ≠ m := by
  rcases mem_T₁.1 hm with rfl | ⟨k', rfl⟩
  · exact child_ne_root _ _
  · intro h
    exact child_ne_root _ _ (child_inj.1 h).1

/-- A child of `(1, 0)` is not in the tree after two expansions. -/
theorem child_zero_child_notMem (k : Fin 2) : (root.child 0).child k ∉ expansionTrees e 2 := by
  intro h
  rcases mem_T₂.1 h with h | ⟨k', hk'⟩
  · rcases mem_T₁.1 h with h | ⟨k', hk'⟩
    · exact child_ne_root _ _ h
    · exact child_ne_root _ _ (child_inj.1 hk'.symm).1
  · exact absurd (child_inj.1 (child_inj.1 hk').1).2 (by decide)

theorem depth_T₀ : depth (expansionTrees e 0) = 0 := by
  simp [depth, Node.root]

theorem finite_T (t : ℕ) : (expansionTrees e t).Finite := by
  induction t with
  | zero => exact finite_singleton _
  | succ t ih => exact ih.union (finite_range _)

theorem one_le_depth {t : ℕ} (ht : 1 ≤ t) : 1 ≤ depth (expansionTrees e t) :=
  le_depth (finite_T t) (expansionTrees_mono e ht (mem_T₁.2 (Or.inr ⟨0, rfl⟩)))

/-- The center of `(1, 0)` is below `1/2`, and that of `(1, 1)` is at least `1/2`. -/
theorem center_child_zero_lt_center_child_one :
    idIco (dyadic.center (root.child 0 : Node 2).1 (root.child 0).2) <
      idIco (dyadic.center (root.child 1 : Node 2).1 (root.child 1).2) := by
  have h₀ := (center_mem_Ico 1 0).2
  have h₁ := (center_mem_Ico 1 1).1
  show idIco (dyadic.center 1 0) < idIco (dyadic.center 1 1)
  norm_num at h₀ h₁
  linarith

/-- The hand-worked run follows the sweeps of SOO up to `3` expansions. -/
theorem runFrom : dyadic.SOORunFrom idIco (fun _ ↦ 1) 3 e 0 := by
  have h₀ : min (depth (expansionTrees e 0)) 1 = 0 := by rw [depth_T₀]; rfl
  have h₁ : min (depth (expansionTrees e 1)) 1 = 1 := by
    have := one_le_depth (t := 1) le_rfl; omega
  have h₂ : min (depth (expansionTrees e 2)) 1 = 1 := by
    have := one_le_depth (t := 2) (by norm_num); omega
  -- Sweep 1 expands the root.
  refine .sweep (j := 1) (by norm_num) ?_ ?_
  · rw [h₀]
    exact .expand (by norm_num) le_rfl isLeaf_singleton_root rfl
      (fun m hm _ ↦ by rw [mem_singleton_iff.1 hm.1]; rfl) bot_le
      (.done (by norm_num) (by norm_num))
  -- Sweep 2 skips depth `0` and expands `(1, 1)`.
  refine .sweep (j := 2) (by norm_num) ?_ ?_
  · rw [h₁]
    refine .skip (by norm_num) (by norm_num) (fun m hm h0 ↦ ?_) ?_
    · rcases mem_T₁.1 hm.1 with rfl | ⟨k, rfl⟩
      · exact absurd hm (not_isLeaf_root le_rfl)
      · exact absurd h0 (by simp)
    refine .expand (by norm_num) le_rfl ⟨mem_T₁.2 (Or.inr ⟨1, rfl⟩),
      fun k hk ↦ child_one_child_ne hk rfl⟩ rfl (fun m hm h1 ↦ ?_) bot_le
      (.done (by norm_num) (by norm_num))
    rcases mem_T₁.1 hm.1 with rfl | ⟨k, rfl⟩
    · exact absurd h1 (by decide)
    · fin_cases k
      · exact center_child_zero_lt_center_child_one.le
      · exact le_rfl
  -- Sweep 3 skips depth `0` and expands `(1, 0)`: the third expansion ends the run.
  refine .sweep (j := 3) (by norm_num) ?_ .finish
  rw [h₂]
  refine .skip (by norm_num) (by norm_num) (fun m hm h0 ↦ ?_) ?_
  · rcases mem_T₂.1 hm.1 with hm' | ⟨k, rfl⟩
    · rcases mem_T₁.1 hm' with rfl | ⟨k, rfl⟩
      · exact absurd hm (not_isLeaf_root (by norm_num))
      · exact absurd h0 (by simp)
    · exact absurd h0 (by simp)
  refine .expand (by norm_num) le_rfl ⟨mem_T₂.2 (Or.inl (mem_T₁.2 (Or.inr ⟨0, rfl⟩))),
    child_zero_child_notMem⟩ rfl (fun m hm h1 ↦ ?_) bot_le .stop
  rcases mem_T₂.1 hm.1 with hm' | ⟨k, rfl⟩
  · rcases mem_T₁.1 hm' with rfl | ⟨k, rfl⟩
    · exact absurd h1 (by decide)
    · fin_cases k
      · exact le_rfl
      · exact absurd hm (fun h ↦ h.2 0 (mem_T₂.2 (Or.inr ⟨0, rfl⟩)))
  · exact absurd h1 (by simp)

/-- The hand-worked run has a returned node, and every returned point is at least `3/4`, the left
end of the cell `[3/4, 1)` of the node `(2, 3)` of the final tree. -/
example : ∃ r, dyadic.IsSOORun idIco (fun _ ↦ 1) 3 e r := runFrom.exists_isSOORun

example {r : Node 2} (h : dyadic.IsSOORun idIco (fun _ ↦ 1) 3 e r) :
    3 / 4 ≤ idIco (dyadic.center r.1 r.2) := by
  have h₃ := (center_mem_Ico 2 3).1
  have hle := h.value_le (m := (root.child 1).child 1)
    (mem_T₃.2 (Or.inl (mem_T₂.2 (Or.inr ⟨1, rfl⟩))))
  rw [show ((root.child 1).child 1 : Node 2) = ⟨2, 3⟩ from rfl] at hle
  norm_num at h₃
  linarith

/-- The leaf `(1, 0)` of the tree after one expansion. -/
theorem isLeaf_child_zero_T₁ : IsLeaf (expansionTrees e 1) (root.child 0) :=
  ⟨mem_T₁.2 (Or.inr ⟨0, rfl⟩), fun k hk ↦ by
    rcases mem_T₁.1 hk with hk | ⟨k', hk'⟩
    · exact child_ne_root _ _ hk
    · exact child_ne_root _ _ (child_inj.1 hk'.symm).1⟩

/-- The leaf `(1, 0)` of the tree after two expansions. -/
theorem isLeaf_child_zero_T₂ : IsLeaf (expansionTrees e 2) (root.child 0) :=
  ⟨mem_T₂.2 (Or.inl (mem_T₁.2 (Or.inr ⟨0, rfl⟩))), child_zero_child_notMem⟩

/-- A node of depth `0` of the tree after `t ≥ 1` expansions is not a leaf. -/
theorem not_isLeaf_of_fst_eq_zero {t : ℕ} (ht : 1 ≤ t) (ht2 : t ≤ 2) {m : Node 2}
    (hm : IsLeaf (expansionTrees e t) m) (h0 : m.1 = 0) : False := by
  have hm₂ : m ∈ expansionTrees e 2 := expansionTrees_mono e ht2 hm.1
  rcases mem_T₂.1 hm₂ with hm₁ | ⟨k, rfl⟩
  · rcases mem_T₁.1 hm₁ with rfl | ⟨k, rfl⟩
    · exact not_isLeaf_root ht hm
    · exact absurd h0 (by simp)
  · exact absurd h0 (by simp)

/-- Every run with budget `3` and the constant depth function `1` expands the root, then `(1, 1)`,
then `(1, 0)`: in sweep 2, `(1, 0)` has a smaller value than `(1, 1)`, and in sweep 3 it is the only
leaf of depth `1`. -/
theorem expansions_eq {e' : ℕ → Node 2} {r' : Node 2}
    (h : dyadic.IsSOORun idIco (fun _ ↦ 1) 3 e' r') :
    e' 0 = root ∧ e' 1 = root.child 1 ∧ e' 2 = root.child 0 := by
  have hr := h.runFrom
  have he₀ : e' 0 = root := mem_singleton_iff.1 (h.isLeaf (t := 0) (by norm_num)).1
  have hT₁ : expansionTrees e' 1 = expansionTrees e 1 :=
    expansionTrees_congr fun s hs ↦ by rw [Nat.lt_one_iff.1 hs, he₀]; rfl
  -- Sweep 1 expands the root and ends at time `1`.
  rcases hr with _ | ⟨-, hs₁, hr⟩
  rw [show min (depth (expansionTrees e' 0)) ((fun _ ↦ 1) 0) = 0 by
    rw [expansionTrees_zero, ← expansionTrees_zero e, depth_T₀]; rfl] at hs₁
  rcases hs₁ with ⟨-, hlt⟩ | _ | ⟨-, -, hskip, -⟩ | ⟨-, -, -, -, -, -, hs₁⟩
  · omega
  · exact absurd (hskip root isLeaf_singleton_root rfl) (not_lt_bot)
  rcases hs₁ with ⟨-, -⟩ | _ | ⟨-, hle, -, -⟩ | ⟨-, hle, -, -, -, -, -⟩
  rotate_left
  · omega
  · omega
  -- Sweep 2 skips depth `0` and expands `(1, 1)` at depth `1`, ending at time `2`.
  rcases hr with _ | ⟨-, hs₂, hr⟩
  rw [show min (depth (expansionTrees e' (0 + 1))) ((fun _ ↦ 1) (0 + 1)) = 1 by
    have := one_le_depth (t := 1) le_rfl; rw [← hT₁] at this
    show min (depth (expansionTrees e' 1)) 1 = 1; omega] at hs₂
  rcases hs₂ with ⟨-, hlt⟩ | _ | ⟨-, -, -, hs₂⟩ | ⟨-, -, hleaf, hfst, -, -, -⟩
  · omega
  rotate_left
  · exact (not_isLeaf_of_fst_eq_zero le_rfl (by norm_num) (hT₁ ▸ hleaf) hfst).elim
  rcases hs₂ with ⟨-, hlt⟩ | _ | ⟨-, -, hskip, -⟩ | ⟨-, -, hleaf, hfst, hmax, -, hs₂⟩
  · omega
  · exact absurd (hskip _ (hT₁ ▸ isLeaf_child_zero_T₁) rfl) not_lt_bot
  have he₁ : e' 1 = root.child 1 := by
    rcases mem_T₁.1 (hT₁ ▸ hleaf.1) with h₀ | ⟨k, hk⟩
    · rw [h₀] at hfst
      exact absurd hfst (by decide)
    · fin_cases k
      · exfalso
        have := hmax (root.child 1) (hT₁ ▸ ⟨mem_T₁.2 (Or.inr ⟨1, rfl⟩),
          fun k hk ↦ child_one_child_ne hk rfl⟩) rfl
        rw [← hk] at this
        exact absurd this (not_le.2 center_child_zero_lt_center_child_one)
      · exact hk.symm
  have hT₂ : expansionTrees e' 2 = expansionTrees e 2 := expansionTrees_congr fun s hs ↦ by
    rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
    · rw [he₀]; rfl
    · rw [he₁]; rfl
  rcases hs₂ with ⟨-, -⟩ | _ | ⟨-, hle, -, -⟩ | ⟨-, hle, -, -, -, -, -⟩
  rotate_left
  · omega
  · omega
  -- Sweep 3 skips depth `0` and expands `(1, 0)`, the only leaf of depth `1`.
  rcases hr with _ | ⟨-, hs₃, -⟩
  rw [show min (depth (expansionTrees e' (0 + 1 + 1))) ((fun _ ↦ 1) (0 + 1 + 1)) = 1 by
    have := one_le_depth (t := 2) (by norm_num); rw [← hT₂] at this
    show min (depth (expansionTrees e' 2)) 1 = 1; omega] at hs₃
  rcases hs₃ with ⟨-, hlt⟩ | _ | ⟨-, -, -, hs₃⟩ | ⟨-, -, hleaf, hfst, -, -, -⟩
  · omega
  rotate_left
  · exact (not_isLeaf_of_fst_eq_zero (by norm_num) le_rfl (hT₂ ▸ hleaf) hfst).elim
  rcases hs₃ with ⟨-, hlt⟩ | _ | ⟨-, -, hskip, -⟩ | ⟨-, -, hleaf, hfst, -, -, -⟩
  · omega
  · exact absurd (hskip _ (hT₂ ▸ isLeaf_child_zero_T₂) rfl) not_lt_bot
  refine ⟨he₀, he₁, ?_⟩
  rcases mem_T₂.1 (hT₂ ▸ hleaf.1) with h₁ | ⟨k, hk⟩
  · rcases mem_T₁.1 h₁ with h₀ | ⟨k, hk⟩
    · rw [h₀] at hfst
      exact absurd hfst (by decide)
    · fin_cases k
      · exact hk.symm
      · rw [← hk] at hleaf
        exact absurd (mem_T₂.2 (Or.inr ⟨0, rfl⟩)) ((hT₂ ▸ hleaf).2 0)
  · rw [← hk] at hfst
    exact absurd hfst (by simp)

/-- The final tree is an exploration tree after `3` expansions, with `3` expanded nodes. -/
example : (expandedNodes (expansionTrees e 3)).ncard = 3 := by
  obtain ⟨r, h⟩ := runFrom.exists_isSOORun
  exact (h.isExplorationTreeAfter le_rfl).ncard_expandedNodes one_le_two

/-! ## A sweep stops at the budget

With the constant depth function `2` and the budget `3`, the third sweep of a run may reach the
depth `2` just after the third expansion; there it stops, and visits no further depth: `skip` and
`done` need a time below the budget. In general, once the `n`-th expansion has taken place, a sweep
only stops, and no sweep ends after the budget. -/

/-- After the third expansion, a sweep reaching the depth `2` (of its range `0, 1, 2`) stops at
time `3`, whatever its `v_max`. -/
example (e' : ℕ → Node 2) (v : WithBot ℝ) : dyadic.SOOSweep idIco 3 e' 2 3 2 v 3 := .stop

example (e' : ℕ → Node 2) (v : WithBot ℝ) {j : ℕ} (hs : dyadic.SOOSweep idIco 3 e' 2 3 2 v j) :
    j = 3 :=
  le_antisymm hs.le_budget hs.le

/-- With budget `1`, there is no sweep at time `2`, past the budget, not even past its range of
depths: `done`, like every constructor but `stop`, needs a time below the budget. -/
example (e' : ℕ → Node 2) : ¬ dyadic.SOOSweep idIco 1 e' 0 2 1 ⊥ 2 := fun hs ↦
  absurd hs.le_budget (by norm_num)

/-! ## Budget `0`, the first expansion, and the shape of a sweep -/

/-- With budget `0`, a run makes no sweep and returns the root. -/
example (hmax : ℕ → ℕ) (e' : ℕ → Node 2) : dyadic.IsSOORun idIco hmax 0 e' root :=
  ⟨.finish, mem_singleton _, fun m hm ↦ by rw [mem_singleton_iff.1 hm]⟩

example (hmax : ℕ → ℕ) (e' : ℕ → Node 2) (r' : Node 2) (h : dyadic.IsSOORun idIco hmax 0 e' r') :
    r' = root :=
  mem_singleton_iff.1 h.mem

/-- In every run with budget at least `1`, the first expanded node is the root. -/
example {X : Type*} {K : ℕ} (P : HierarchicalPartition X K) (f : X → ℝ) (hmax : ℕ → ℕ) {n : ℕ}
    (hn : 1 ≤ n) {e' : ℕ → Node K} {r' : Node K} (h : P.IsSOORun f hmax n e' r') : e' 0 = root :=
  mem_singleton_iff.1 (h.isLeaf hn).1

/-- Within a sweep, the expanded nodes have increasing depths, at most `h_top`, and nondecreasing
values. -/
example {X : Type*} {K : ℕ} (P : HierarchicalPartition X K) (f : X → ℝ) {n htop i j : ℕ}
    {e' : ℕ → Node K} (hs : P.SOOSweep f n e' htop i 0 ⊥ j) {s s' : ℕ} (his : i ≤ s)
    (hss' : s < s') (hs'j : s' < j) :
    (e' s).1 < (e' s').1 ∧ (e' s').1 ≤ htop ∧
      f (P.center (e' s).1 (e' s).2) ≤ f (P.center (e' s').1 (e' s').2) :=
  ⟨hs.fst_lt_fst his hss' hs'j, (hs.le_fst_and_le (his.trans hss'.le) hs'j).2.1,
    hs.value_le_value his hss' hs'j⟩

end CSLibExtTest.MachineLearning.OptimisticOptimization.SOOTests
