/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.StoSOOLoss
public import CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOOConcentrationTests
import CSLibExt.MachineLearning.OptimisticOptimization.StoSOODepth
public import CSLibExtTest.MachineLearning.OptimisticOptimization.AssumptionsTests

/-!
# Tests for the loss of StoSOO

* A run exists for the budget `n = k + 1` when a child of the root has a center other than that
  of the root: StoSOO evaluates the center of the root `k` times, expands the root, and evaluates
  the center of a child.
* Constant stacks on the one-point probability space, with a constant objective, satisfy the
  hypotheses on the stacks, the rewards and the runs, and the loss bound applies to them.
* A concrete instance with no hypothesis left: the dyadic partition of `[0, 1)` of the tests of
  the assumptions, with the semi-metric `|x - y|`, the diameter bound `δ(h) = 2^{-h-1}` and the
  constant `ν = 1`, a constant objective, for which `d = 1` and `C = 3 + 3 δ(0)` satisfy the
  `1/3`-near-optimality condition up to `3 δ(0)`, `H = 1`, `m = 1`, `k = 8`, the budget `n = 9`,
  `δ = 1/4` and constant stacks.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOOLoss

open Finset unitInterval MeasureTheory Cslib.MachineLearning.OptimisticOptimization
open Cslib.MachineLearning.OptimisticOptimization.StoSOO
open CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOOConcentration

variable {X : Type*} {K : ℕ}

-- The run `isRun_succ` and `dyadic_point_child_ne` are public, for the tests of the loss of StoSOO
-- for exponentially decreasing diameters.

open Classical in
/-- For `k ≥ 1`, `H ≥ 1` and `0 < δ < 1`, if a child of the root has a center other than that of
the root, StoSOO has a run with the budget `n = k + 1`, for every rule to break ties and all
rewards: its first `2 k + 4` steps. -/
public theorem isRun_succ (P : HierarchicalPartition X K) {k H : ℕ} (hk : 1 ≤ k) (hH : 1 ≤ H)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (τ : TieRule K) (y : ℕ → I) {c : Fin K}
    (hc : point P (Node.root.child c) ≠ point P Node.root) :
    IsRun P k H (k + 1) δ τ y (actions P k H τ (bValue P k (k + 1) δ y) (2 * k + 4))
      (point P (τ.argmax (expanded (state P k H τ (bValue P k (k + 1) δ y) (2 * k + 4)).tree)
        fun a ↦ mean P (state P k H τ (bValue P k (k + 1) δ y) (2 * k + 4)).evals y
          (point P a))) := by
  set b := bValue P k (k + 1) δ y with hb
  set T1 : Finset (Node K) := {Node.root} ∪ univ.image Node.root.child with hT1
  have h21 := state_two_mul_add_one P k H (k + 1) δ τ y hk
  have hroot : Node.root.child c ∈ T1 := mem_union_right _ (mem_image_of_mem _ (mem_univ c))
  have hdepth : depth (T1 : Set (Node K)) = 1 := by
    rw [depth_coe]
    refine le_antisymm (Finset.sup_le fun a ha ↦ ?_) (le_sup (f := fun a ↦ a.1) hroot)
    rcases mem_union.1 ha with ha | ha
    · rw [mem_singleton.1 ha]
      exact Nat.zero_le _
    · obtain ⟨c', -, rfl⟩ := mem_image.1 ha
      exact le_rfl
  have h22 : state P k H τ b (2 * k + 2) = ⟨T1, 0, 1, 0, List.replicate k Node.root⟩ := by
    rw [show 2 * k + 2 = 2 * k + 1 + 1 by ring, state_succ, hb, h21,
      step_of_top_lt P k H τ _ (by simp)]
    simp only [State.mk.injEq, true_and, and_true]
    rw [← hT1, hdepth]
    exact ⟨rfl, Nat.min_eq_left hH⟩
  have h23 : state P k H τ b (2 * k + 3) = ⟨T1, 1, 1, 0, List.replicate k Node.root⟩ := by
    rw [show 2 * k + 3 = 2 * k + 2 + 1 by ring, state_succ, h22,
      step_of_not_acts P k H τ b (by simp) ?_]
    rintro ⟨-, hne, -⟩
    change (leaves T1 0).Nonempty at hne
    rw [leaves_zero_eq_empty hroot] at hne
    exact not_nonempty_empty hne
  set s3 : State K := ⟨T1, 1, 1, 0, List.replicate k Node.root⟩ with hs3
  have hleaf : Node.root.child c ∈ leaves s3.tree s3.level := by
    rw [mem_leaves]
    refine ⟨rfl, mem_coe.2 hroot, fun c' hc' ↦ ?_⟩
    rcases mem_union.1 (mem_coe.1 hc') with h | h
    · exact Node.child_ne_root _ _ (mem_singleton.1 h)
    · obtain ⟨c'', -, he⟩ := mem_image.1 h
      have := congrArg Sigma.fst he
      simp [Node.root] at this
  have hcount0 : count P (List.replicate k Node.root) (point P (Node.root.child c)) = 0 := by
    rw [count_eq_countP, List.countP_eq_zero]
    intro a ha
    rw [List.eq_of_mem_replicate ha]
    simpa using hc.symm
  have hpick_top : b s3.evals (pick τ b s3) = ⊤ := by
    have h1 : b s3.evals (Node.root.child c) = ⊤ := bValue_of_count_eq_zero hcount0
    exact top_le_iff.1 (h1 ▸ τ.le_argmax (b s3.evals) hleaf)
  have hacts : Acts τ b s3 := ⟨le_rfl, ⟨_, hleaf⟩, by rw [hpick_top]; exact le_top⟩
  have hcnt : count P s3.evals (point P (pick τ b s3)) < k := by
    by_contra hge
    exact bValue_ne_top (by omega) hpick_top
  have h24 : state P k H τ b (2 * k + 4) =
      ⟨T1, 2, 1, ⊤, List.replicate k Node.root ++ [pick τ b s3]⟩ := by
    rw [show 2 * k + 4 = 2 * k + 3 + 1 by ring, state_succ, h23,
      step_of_acts_of_lt P k H τ b hacts hcnt, hpick_top]
  have hcard : 2 ≤ (centersUpTo P H).card := by
    have hsub : ({point P Node.root, point P (Node.root.child c)} : Finset X) ⊆
        centersUpTo P H := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact point_mem_centersUpTo (by simp [Node.root])
      · rw [mem_singleton.1 hx]
        exact point_mem_centersUpTo (show (0 : ℕ) + 1 ≤ H by omega)
    have := card_le_card hsub
    rwa [card_pair hc.symm] at this
  refine isRun_iff.2 ⟨hk, le_rfl, by nlinarith, hδ0, hδ1, 2 * k + 4, ?_, fun j hj ↦ ?_, rfl, ?_,
    rfl⟩
  · rw [h24]
    simp
  · have := length_evals_mono P k H τ b (show j ≤ 2 * k + 3 by omega)
    have h' : (state P k H τ b j).evals.length ≤ k := by simpa [h23, hs3] using this
    change (state P k H τ b j).evals.length < k + 1
    omega
  · rw [h24]
    exact ⟨Node.root, by
      rw [expanded_eq, mem_filter]
      exact ⟨mem_union_left _ (mem_singleton_self _), c, hroot⟩⟩

open Classical in
/-- Constant stacks `Z x u ω = c` on the one-point probability space, with the constant objective
`c`, the constant rewards `c` and the runs of `isRun_succ`, satisfy the hypotheses of the loss of
StoSOO on stacks, rewards and runs, and the loss bound then applies, for every partition, every
`ℓ`, `w`, `ν`, `d` and `C` that satisfy its other hypotheses, and a child of the root whose center
differs from that of the root. -/
example (P : HierarchicalPartition X K) {ℓ : SemiMetric X} {w : ℕ → ℝ}
    (hw : P.BoundsDiameters ℓ w) {ν d C : ℝ} (hshape : P.WellShaped ℓ w ν) (c : I)
    (hcond : NearOptimalityCondition ℓ (fun _ ↦ (c : ℝ)) (ν / 3) (3 * w 0) d C) (hd : 0 ≤ d)
    (hC : 0 < C) {k H m : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hk1 : 1 ≤ k) (hH : 1 ≤ H)
    (hm : ∀ x, ((nodesUpTo K (H - 1)).filter fun a ↦ point P a = x).card ≤ m)
    (hk : 4 * K * H * m ≤ k) (τ : TieRule K) {c₀ : Fin K}
    (hc₀ : point P (Node.root.child c₀) ≠ point P Node.root) :
    ∃ hn, IsLeast {h : ℕ | ((k + 1 : ℕ) : ℝ) ≤
        4 * C * k * H * ∑ l ∈ range (h + 1), Real.rpow (w l + 2 * eps k (k + 1) δ) (-d)} hn ∧
      1 - 2 * δ ≤ (Measure.dirac ()).real {_ω : Unit | ∀ h ≤ H,
        (h = 0 ∨ (h + 1 ≤ hn ∧ 2 * eps k (k + 1) δ * Real.rpow (K * H * m) (1 / 2) ≤ w h)) →
          loss (fun _ ↦ (c : ℝ)) (point P (τ.argmax
            (expanded (state P k H τ (bValue P k (k + 1) δ fun _ ↦ c) (2 * k + 4)).tree)
            fun a ↦ mean P (state P k H τ (bValue P k (k + 1) δ fun _ ↦ c) (2 * k + 4)).evals
              (fun _ ↦ c) (point P a))) ≤ 2 * eps k (k + 1) δ + w h} :=
  measureReal_loss_le_ge (μ := Measure.dirac ()) P
    ⟨point P Node.root, fun x ↦ ⟨le_rfl, by simpa using ℓ.nonneg x _⟩⟩ hw hshape hcond hd hC
    hm hk τ (Z := fun _ _ _ ↦ c) (fun _ _ _ _ ↦ measurable_const) (iIndepFun_const_unit _)
    (fun _ _ _ _ ↦ by simp) (y := fun _ _ ↦ c) (fun _ ↦ fun _ _ _ _ ↦ rfl)
    (fun _ ↦ isRun_succ P hk1 hH hδ0 hδ1 τ _ hc₀)

/-! ### A concrete instance on the dyadic partition -/

/-- In `[0, 1)`, a finite set whose distinct points are at distance at least `r > 0` from each
other has at most `1 / r + 1` points. -/
theorem card_le_of_le_abs_sub {S : Finset (Set.Ico (0 : ℝ) 1)} {r : ℝ} (hr : 0 < r)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ |(x : ℝ) - y|) : (S.card : ℝ) ≤ 1 / r + 1 := by
  have hinj : Set.InjOn (fun x : Set.Ico (0 : ℝ) 1 ↦ ⌊(x : ℝ) / r⌋₊) S := by
    intro x hx y hy hxy
    by_contra hne
    have hxy' := hS x hx y hy hne
    have hx0 : 0 ≤ (x : ℝ) / r := div_nonneg x.2.1 hr.le
    have hy0 : 0 ≤ (y : ℝ) / r := div_nonneg y.2.1 hr.le
    have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one ((x : ℝ) / r)
    have h3 := Nat.floor_le hy0
    have h4 := Nat.lt_floor_add_one ((y : ℝ) / r)
    simp only at hxy
    rw [hxy] at h1 h2
    have h5 : |(x : ℝ) / r - y / r| < 1 := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos hr, div_lt_one hr] at h5
    linarith
  have hmaps : ∀ x ∈ S, ⌊(x : ℝ) / r⌋₊ ∈ range (⌊1 / r⌋₊ + 1) := by
    intro x _
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.floor_mono (div_le_div_of_nonneg_right x.2.2.le hr.le)
  have hc := card_le_card_of_injOn _ hmaps hinj
  rw [card_range] at hc
  have h5 : ((⌊1 / r⌋₊ : ℕ) : ℝ) ≤ 1 / r := Nat.floor_le (by positivity)
  have h6 : (S.card : ℝ) ≤ ⌊1 / r⌋₊ + 1 := by exact_mod_cast hc
  linarith

/-- For the semi-metric `|x - y|` on `[0, 1)`, every objective and every `ε₀` satisfy the
`1/3`-near-optimality condition up to `ε₀` with `d = 1` and `C = 3 + ε₀`. -/
theorem nearOptimalityCondition_absDist (f : Set.Ico (0 : ℝ) 1 → ℝ) (ε₀ : ℝ) :
    NearOptimalityCondition absDist f (1 / 3) ε₀ 1 (3 + ε₀) := by
  intro ε hε hεε₀ S _ hdisj
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε / 3 ≤ |(x : ℝ) - y| := by
    intro x hx y hy hne
    by_contra hlt
    push Not at hlt
    have h1 : y ∈ absDist.ball x (1 / 3 * ε) := by
      rw [SemiMetric.mem_ball, absDist_apply]
      linarith
    have h2 : y ∈ absDist.ball y (1 / 3 * ε) := by
      rw [SemiMetric.mem_ball, absDist_apply, sub_self, abs_zero]
      positivity
    exact Set.disjoint_left.1 (hdisj (mem_coe.2 hx) (mem_coe.2 hy) hne) h1 h2
  have hc := card_le_of_le_abs_sub (by positivity) hsep
  rw [Real.rpow_neg_one]
  have h1 : 1 / (ε / 3) = 3 * ε⁻¹ := by field_simp
  have h2 : 1 ≤ ε₀ * ε⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hε]
    linarith
  rw [h1] at hc
  nlinarith

/-- The center of the child `(1, 0)` of the root of the dyadic partition, `1/4`, differs from
that of the root, `1/2`. -/
public theorem dyadic_point_child_ne :
    point dyadic (Node.root.child 0) ≠ point dyadic (Node.root : Node 2) := by
  intro he
  have e1 : point dyadic (Node.root.child 0) = dyadicCenter 1 0 := by
    simp only [point, dyadic_center]
    rfl
  have e0 : point dyadic (Node.root : Node 2) = dyadicCenter 0 0 := by
    simp only [point, dyadic_center]
    rfl
  have hc1 := two_pow_mul_dyadicCenter 1 0
  have hc0 := two_pow_mul_dyadicCenter 0 0
  rw [e1, e0] at he
  rw [he] at hc1
  norm_num at hc1 hc0
  linarith

open Classical in
/-- On the dyadic partition, with the semi-metric `|x - y|`, `w(h) = 2^{-h-1}`, `ν = 1`, the
constant objective `c`, `d = 1` and `C = 3 + 3 w(0)`, `H = 1`, `m = 1`, `k = 8`, the budget
`n = 9 = k + 1`, `δ = 1/4`, the rule that breaks ties lexicographically, and constant stacks on
the one-point probability space, the loss bound holds with probability at least `1/2`. -/
example (c : I) :
    ∃ hn, IsLeast {h : ℕ | ((8 + 1 : ℕ) : ℝ) ≤
        4 * (3 + 3 * halfLength 0) * (8 : ℕ) * (1 : ℕ) *
          ∑ l ∈ range (h + 1), Real.rpow (halfLength l + 2 * eps 8 (8 + 1) (1 / 4)) (-1)} hn ∧
      1 - 2 * (1 / 4) ≤ (Measure.dirac ()).real {_ω : Unit | ∀ h ≤ 1,
        (h = 0 ∨ (h + 1 ≤ hn ∧ 2 * eps 8 (8 + 1) (1 / 4) *
          Real.rpow ((2 : ℕ) * (1 : ℕ) * (1 : ℕ)) (1 / 2) ≤ halfLength h)) →
          loss (fun _ ↦ (c : ℝ)) (point dyadic ((TieRule.lex 2).argmax
            (expanded (state dyadic 8 1 (TieRule.lex 2)
              (bValue dyadic 8 (8 + 1) (1 / 4) fun _ ↦ c) (2 * 8 + 4)).tree)
            fun a ↦ mean dyadic (state dyadic 8 1 (TieRule.lex 2)
              (bValue dyadic 8 (8 + 1) (1 / 4) fun _ ↦ c) (2 * 8 + 4)).evals
              (fun _ ↦ c) (point dyadic a))) ≤ 2 * eps 8 (8 + 1) (1 / 4) + halfLength h} :=
  measureReal_loss_le_ge (μ := Measure.dirac ()) dyadic
    ⟨point dyadic Node.root, fun x ↦ ⟨le_rfl, by simpa using absDist.nonneg x _⟩⟩
    dyadic_boundsDiameters dyadic_wellShaped
    (nearOptimalityCondition_absDist (fun _ ↦ (c : ℝ)) (3 * halfLength 0)) zero_le_one
    (by linarith [dyadic_boundsDiameters.1 0])
    (fun x ↦ by
      convert (card_filter_le (nodesUpTo 2 (1 - 1)) fun a ↦ point dyadic a = x).trans
        (show (nodesUpTo 2 (1 - 1)).card ≤ 1 by decide))
    (by norm_num) (TieRule.lex 2) (Z := fun _ _ _ ↦ c) (fun _ _ _ _ ↦ measurable_const)
    (iIndepFun_const_unit _) (fun _ _ _ _ ↦ by simp) (y := fun _ _ ↦ c)
    (fun _ ↦ fun _ _ _ _ ↦ rfl)
    (fun _ ↦ isRun_succ dyadic (by norm_num) (le_refl 1) (by norm_num) (by norm_num)
      (TieRule.lex 2) _ dyadic_point_child_ne)

end CSLibExtTest.MachineLearning.OptimisticOptimization.StoSOOLoss
