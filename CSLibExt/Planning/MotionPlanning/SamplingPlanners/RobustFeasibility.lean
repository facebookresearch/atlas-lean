/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.Completeness
public import CSLibExt.Planning.MotionPlanning.SamplingPlanners.Probability
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Order.LiminfLimsup

/-!
# Robust feasibility and graph success for sampling-based planners

Interface definitions for the robust feasibility and probabilistic completeness
notions of Karaman and Frazzoli, *Sampling-based Algorithms for Optimal Motion
Planning*, IJRR 2011 (cited as KF, by page of the 2011 author manuscript), and for
the point-goal robustness of Solovey, Janson, Schmerling, Frazzoli and Pavone,
*Revisiting the Asymptotic Optimality of RRT\**, ICRA 2020 (arXiv:1909.09688v2).

* Clearance: the closed `δ`-interior `deltaInterior`, strong clearance
  `StrongClearance` (KF pp. 16-17), and its relation to the open thickenings used by
  `PathProblem.RobustlyFeasible`. Fixed-radius open and closed conditions differ;
  only the positive-radius existential versions agree.
* Length and admissibility: `pathLength` is the extended total variation of a path
  on `[0, 1]`, infinite exactly on nonrectifiable paths, and `IsBVPath` is KF's
  finite-variation admissibility (KF Definition 1). Mathlib's `Path` is kept.
* Point goals: `PathProblem.IsRobustPath` and `PathProblem.robustOptimum` give
  Solovey et al.'s robust paths and robust optimum, compatible with the existing
  `PathProblem.RobustlyFeasible`.
* Region goals: `RegionProblem` carries KF's free set, initial configuration and
  goal region. Feasibility ends in the closure of the goal, while graph success
  (`GoalReached`) needs an actual goal vertex. The source domain uses goal openness
  relative to the free set (`RegionProblem.IsGoalRelOpen`); ambient openness is a
  sufficient special case.
* Oracles: filter faithfulness and geometric link soundness and completeness are
  separate facts; `OraclesFaithful` is the exact bundle of KF's straight-line model.
  None of them says anything about nearest-vertex selection, steering or costs. Every
  edge of a native output was accepted by the local planner, so with a sound local
  planner every edge segment lies in the free set.
* Success events: KF Definition 14's event for each native planner at raw sample
  size `N`; their measurability under measurable oracles, a measurable goal, and a
  standard Borel configuration space (in that Borel reading, a closed goal
  meets the goal hypothesis through `IsClosed.measurableSet`, a goal
  closure through `isClosed_closure.measurableSet`); the liminf form of
  the limit clause; and the free-set sampling law of the box domain.

No planner completeness or optimality theorem is proved here, and no path-returning
planner answer is decoded from the native graphs.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Cslib.Planning.MotionPlanning

/-! ## Clearance -/

/-- The closed `δ`-interior of a set `F` (KF p. 16): the points of `F` whose closed
`δ`-ball lies in `F`. Source use has `δ > 0`. For a fixed radius this closed-ball notion
differs from the open-thickening notion of `PathProblem.RobustlyFeasible`. -/
def deltaInterior {C : Type*} [PseudoMetricSpace C] (F : Set C) (δ : ℝ) : Set C :=
  {x | x ∈ F ∧ Metric.closedBall x δ ⊆ F}

/-- Strong `δ`-clearance (KF pp. 16-17): every point of the path lies in the closed
`δ`-interior of `F`. This is a purely geometric predicate on a `Path`; it does not
assert finite total variation (see `IsBVPath`). -/
def StrongClearance {C : Type*} [PseudoMetricSpace C] (F : Set C) (δ : ℝ) {x y : C}
    (σ : Path x y) : Prop :=
  ∀ t, σ t ∈ deltaInterior F δ

/-- For `δ ≥ 0`, strong `δ`-clearance says that the closed `δ`-thickening of the range
lies in `F`. -/
theorem strongClearance_iff_cthickening_subset {C : Type*} [PseudoMetricSpace C]
    {F : Set C} {δ : ℝ} (hδ : 0 ≤ δ) {x y : C} (σ : Path x y) :
    StrongClearance F δ σ ↔ Metric.cthickening δ (Set.range σ) ⊆ F := by
  constructor
  · intro h z hz
    rw [(isCompact_range σ.continuous).cthickening_eq_biUnion_closedBall hδ] at hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨w, ⟨t, rfl⟩, hmem⟩ := hz
    obtain ⟨-, hsub⟩ := h t
    exact hsub hmem
  · intro h t
    refine ⟨h (Metric.self_subset_cthickening _ (Set.mem_range_self t)), ?_⟩
    exact (Metric.closedBall_subset_cthickening (Set.mem_range_self t) δ).trans h

/-- Some positive strong clearance is equivalent to some positive open thickening of the
range lying in `F`. The radii differ; only the existential statements agree. -/
theorem exists_strongClearance_iff_exists_thickening {C : Type*} [PseudoMetricSpace C]
    {F : Set C} {x y : C} (σ : Path x y) :
    (∃ δ > 0, StrongClearance F δ σ) ↔ ∃ δ > 0, Metric.thickening δ (Set.range σ) ⊆ F := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, (Metric.thickening_subset_cthickening δ _).trans ?_⟩
    exact (strongClearance_iff_cthickening_subset hδ.le σ).mp h
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ / 2, by linarith, ?_⟩
    intro t
    refine ⟨h (Metric.self_subset_thickening hδ _ (Set.mem_range_self t)), ?_⟩
    have hsub : Metric.closedBall (σ t) (δ / 2) ⊆ Metric.ball (σ t) δ :=
      Metric.closedBall_subset_ball (by linarith)
    exact hsub.trans ((Metric.ball_subset_thickening (Set.mem_range_self t) δ).trans h)

/-- Strong clearance is preserved when the radius decreases. -/
theorem StrongClearance.mono {C : Type*} [PseudoMetricSpace C] {F : Set C} {δ δ' : ℝ}
    (hδ : δ' ≤ δ) {x y : C} {σ : Path x y} (h : StrongClearance F δ σ) :
    StrongClearance F δ' σ := by
  intro t
  obtain ⟨hmem, hsub⟩ := h t
  refine ⟨hmem, ?_⟩
  exact (Metric.closedBall_subset_closedBall hδ).trans hsub

/-! ## Point-goal robust paths -/

/-- A robust point-goal path (Solovey et al., p. 2), in the open-thickening form of
`PathProblem.RobustlyFeasible`: some positive open thickening of its range lies in the
free set. -/
def PathProblem.IsRobustPath {C : Type*} [MetricSpace C] (P : PathProblem C)
    (γ : Path P.qI P.qG) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ Metric.thickening δ (Set.range γ) ⊆ P.free

/-- A positive thickening inside the free set makes the path collision free. -/
theorem PathProblem.IsRobustPath.isSolution {C : Type*} [MetricSpace C]
    {P : PathProblem C} {γ : Path P.qI P.qG} (h : P.IsRobustPath γ) :
    PathProblem.IsSolution C P γ := by
  obtain ⟨δ, hδ, hsub⟩ := h
  intro t
  exact hsub (Metric.self_subset_thickening hδ _ (Set.mem_range_self t))

/-- The existing robust feasibility is the existence of a robust path. -/
theorem PathProblem.robustlyFeasible_iff_exists_isRobustPath {C : Type*} [MetricSpace C]
    (P : PathProblem C) : P.RobustlyFeasible ↔ ∃ γ : Path P.qI P.qG, P.IsRobustPath γ := by
  constructor
  · rintro ⟨γ, δ, hδ, -, hsub⟩
    exact ⟨γ, δ, hδ, hsub⟩
  · rintro ⟨γ, h⟩
    have hsol := PathProblem.IsRobustPath.isSolution h
    obtain ⟨δ, hδ, hsub⟩ := h
    exact ⟨γ, δ, hδ, hsol, hsub⟩

/-! ## Path length and admissibility -/

/-- The length of a path: the extended total variation of `Path.extend` on `[0, 1]`.
It is `⊤` exactly on nonrectifiable paths. -/
noncomputable def pathLength {C : Type*} [PseudoEMetricSpace C] {x y : C}
    (γ : Path x y) : ℝ≥0∞ :=
  eVariationOn γ.extend (Set.Icc 0 1)

/-- A sum over `Fin n` of consecutive distances equals the sum over `range n`. -/
private theorem fin_sum_edist_eq_sum_range {C : Type*} [PseudoEMetricSpace C] (g : ℕ → C)
    (n : ℕ) : (∑ i : Fin n, edist (g (↑i + 1)) (g ↑i))
    = ∑ i ∈ Finset.range n, edist (g (i + 1)) (g i) :=
  Fin.sum_univ_eq_sum_range (fun k => edist (g (k + 1)) (g k)) n

/-- A strict-partition sum equals the corresponding monotone-sequence sum. -/
private theorem partition_sum_eq_range_sum {C : Type*} [PseudoEMetricSpace C] {x y : C}
    (γ : Path x y) (m : ℕ) (τ : Fin (m + 1) → unitInterval) (w : ℕ → ℝ)
    (hw : ∀ (k : ℕ) (h : k < m + 1), w k = ↑(τ ⟨k, h⟩)) :
    (∑ i : Fin m, edist (γ (τ i.succ)) (γ (τ i.castSucc)))
      = ∑ i ∈ Finset.range m, edist (⇑γ.extend (w (i + 1))) (⇑γ.extend (w i)) := by
  calc (∑ i : Fin m, edist (γ (τ i.succ)) (γ (τ i.castSucc)))
      = ∑ i : Fin m, edist (⇑γ.extend (w (↑i + 1))) (⇑γ.extend (w ↑i)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hi : (i : ℕ) < m := i.2
        have hi1 : (i : ℕ) + 1 < m + 1 := by omega
        have hi0 : (i : ℕ) < m + 1 := by omega
        have e1 : τ ⟨↑i + 1, hi1⟩ = τ i.succ :=
          congrArg τ (Fin.ext (Fin.val_succ i).symm)
        have e0 : τ ⟨↑i, hi0⟩ = τ i.castSucc :=
          congrArg τ (Fin.ext (Fin.val_castSucc i).symm)
        have h1 : ⇑γ.extend (w (↑i + 1)) = γ (τ i.succ) := by
          rw [hw (↑i + 1) hi1, e1]
          exact Path.extend_extends' γ (τ i.succ)
        have h2 : ⇑γ.extend (w ↑i) = γ (τ i.castSucc) := by
          rw [hw (↑i) hi0, e0]
          exact Path.extend_extends' γ (τ i.castSucc)
        rw [h1, h2]
    _ = ∑ i ∈ Finset.range m, edist (⇑γ.extend (w (i + 1))) (⇑γ.extend (w i)) :=
        fin_sum_edist_eq_sum_range (fun k => ⇑γ.extend (w k)) m

/-- The length is KF's total variation: the supremum, over partitions
`0 = τ₀ < τ₁ < ⋯ < τₙ = 1`, of the sums of consecutive distances. -/
theorem pathLength_eq_iSup_partition {C : Type*} [PseudoEMetricSpace C] {x y : C}
    (γ : Path x y) :
    pathLength γ = ⨆ (n : ℕ) (τ : Fin (n + 1) → unitInterval) (_ : StrictMono τ) (_ : τ 0 = 0)
      (_ : τ (Fin.last n) = 1), ∑ i : Fin n, edist (γ (τ i.succ)) (γ (τ i.castSucc)) := by
  unfold pathLength
  apply le_antisymm
  · unfold eVariationOn
    apply iSup_le
    rintro ⟨n, w, hw, hws⟩
    set S : Finset ℝ := insert 0 (insert 1 (Finset.image w (Finset.range (n + 1)))) with hS
    have h0S : (0:ℝ) ∈ S := by simp [hS]
    have h1S : (1:ℝ) ∈ S := by simp [hS]
    have hSIcc : ∀ t ∈ S, t ∈ Set.Icc (0:ℝ) 1 := by
      intro t ht
      simp only [hS, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at ht
      rcases ht with rfl | rfl | ⟨i, -, rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hws i
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0S⟩
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 := ⟨S.card - 1, by omega⟩
    set s : Fin (m + 1) ↪o ℝ := S.orderEmbOfFin hm
    have hsmem : ∀ j, s j ∈ S := fun j => Finset.orderEmbOfFin_mem S hm j
    have hsIcc : ∀ j, s j ∈ Set.Icc (0:ℝ) 1 := fun j => hSIcc _ (hsmem j)
    have hrange : Set.range ⇑s = (↑S : Set ℝ) := Finset.range_orderEmbOfFin S hm
    have hmem_range : ∀ t ∈ S, ∃ j, s j = t := by
      intro t ht
      have htr : t ∈ Set.range ⇑s := by
        rw [hrange]
        exact Finset.mem_coe.mpr ht
      obtain ⟨j, hj⟩ := htr
      exact ⟨j, hj⟩
    have hs0 : s 0 = 0 := by
      have hle : s 0 ≤ 0 := by
        obtain ⟨j, hj⟩ := hmem_range 0 h0S
        calc s 0 ≤ s j := s.monotone (Fin.zero_le j)
          _ = 0 := hj
      exact le_antisymm hle (hsIcc 0).1
    have hs1 : s (Fin.last m) = 1 := by
      have hge : (1:ℝ) ≤ s (Fin.last m) := by
        obtain ⟨j, hj⟩ := hmem_range 1 h1S
        calc (1:ℝ) = s j := hj.symm
          _ ≤ s (Fin.last m) := s.monotone (Fin.le_last j)
      exact le_antisymm (hsIcc _).2 hge
    set τ : Fin (m + 1) → unitInterval := fun j => ⟨s j, hsIcc j⟩
    have hτmono : StrictMono τ := fun _ _ hab => s.strictMono hab
    have hτ0 : τ 0 = 0 := Subtype.ext hs0
    have hτ1 : τ (Fin.last m) = 1 := Subtype.ext hs1
    set u' : ℕ → ℝ := fun k => s ⟨min k m, by omega⟩
    have hu'_mono : Monotone u' := by
      intro a b hab
      change s ⟨min a m, by omega⟩ ≤ s ⟨min b m, by omega⟩
      exact s.monotone (Fin.mk_le_mk.mpr (min_le_min_right m hab))
    have hu'_eq : ∀ (k : ℕ) (h : k < m + 1), u' k = s ⟨k, h⟩ := by
      intro k h
      have hmin : min k m = k := Nat.min_eq_left (by omega)
      change s ⟨min k m, by omega⟩ = s ⟨k, h⟩
      exact congrArg _ (Fin.ext hmin)
    have hw_eq' : ∀ (k : ℕ) (h : k < m + 1), u' k = ↑(τ ⟨k, h⟩) := by
      intro k h
      rw [hu'_eq k h]
    have himg : u' '' Set.Iic m = (↑S : Set ℝ) := by
      ext t
      simp only [Set.mem_image, Set.mem_Iic, Finset.mem_coe]
      constructor
      · rintro ⟨k, -, rfl⟩
        exact Finset.orderEmbOfFin_mem S hm ⟨min k m, by omega⟩
      · intro ht
        obtain ⟨j, hj⟩ := hmem_range t ht
        have hjlt : (j : ℕ) < m + 1 := j.2
        have e : (⟨(↑j), hjlt⟩ : Fin (m + 1)) = j := Fin.ext rfl
        refine ⟨↑j, by omega, ?_⟩
        rw [hu'_eq ↑j hjlt, e]
        exact hj
    have hus : ∀ i ≤ n, w i ∈ (↑S : Set ℝ) := by
      intro i hi
      have hi' : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      apply Finset.mem_coe.mpr
      rw [hS]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem w hi'))
    have hle : (∑ i ∈ Finset.range n, edist (⇑γ.extend (w (i + 1))) (⇑γ.extend (w i)))
        ≤ eVariationOn ⇑γ.extend ↑S :=
      eVariationOn.sum_le_of_monotoneOn_Iic (hw.monotoneOn (Set.Iic n)) hus
    have hvar : eVariationOn ⇑γ.extend (↑S : Set ℝ)
        = ∑ j : Fin m, edist (γ (τ j.succ)) (γ (τ j.castSucc)) := by
      have himg' : eVariationOn ⇑γ.extend (↑S : Set ℝ)
          = eVariationOn ⇑γ.extend (u' '' Set.Iic m) := by
        rw [himg]
      have hvar' := eVariationOn.image_range_of_monotone ⇑γ.extend hu'_mono m
      rw [himg', hvar']
      have hcomm : (∑ i ∈ Finset.range m, edist (⇑γ.extend (u' i)) (⇑γ.extend (u' (i + 1))))
          = ∑ i ∈ Finset.range m, edist (⇑γ.extend (u' (i + 1))) (⇑γ.extend (u' i)) :=
        Finset.sum_congr rfl (fun i _ => edist_comm _ _)
      rw [hcomm]
      exact (partition_sum_eq_range_sum γ m τ u' hw_eq').symm
    refine hle.trans ?_
    rw [hvar]
    refine le_iSup_of_le m (le_iSup_of_le τ (le_iSup_of_le hτmono ?_))
    exact le_iSup_of_le hτ0 (le_iSup_of_le hτ1 le_rfl)
  · simp only [iSup_le_iff]
    intro n τ hτ _ _
    set w : ℕ → ℝ := fun k => ↑(τ ⟨min k n, by omega⟩) with hw'
    have hw_mono : Monotone w := by
      intro a b hab
      change ↑(τ ⟨min a n, by omega⟩) ≤ ↑(τ ⟨min b n, by omega⟩)
      exact hτ.monotone (Fin.mk_le_mk.mpr (min_le_min_right n hab))
    have hw_mem : ∀ k, w k ∈ Set.Icc (0:ℝ) 1 := fun k => (τ ⟨min k n, by omega⟩).2
    have hw_eq : ∀ (k : ℕ) (h : k < n + 1), w k = ↑(τ ⟨k, h⟩) := by
      intro k h
      have hmin : min k n = k := Nat.min_eq_left (by omega)
      have hfin : ∀ p : min k n < n + 1, (⟨min k n, p⟩ : Fin (n + 1)) = ⟨k, h⟩ :=
        fun _ => Fin.ext hmin
      simp only [hw']
      rw [hfin _]
    rw [partition_sum_eq_range_sum γ n τ w hw_eq]
    exact eVariationOn.sum_le hw_mono hw_mem

/-- KF path admissibility (Definition 1): finite total variation on `[0, 1]`. -/
def IsBVPath {C : Type*} [PseudoEMetricSpace C] {x y : C} (γ : Path x y) : Prop :=
  BoundedVariationOn γ.extend (Set.Icc 0 1)

/-- A path is admissible exactly when its length is finite. -/
theorem isBVPath_iff_pathLength_lt_top {C : Type*} [PseudoEMetricSpace C] {x y : C}
    (γ : Path x y) : IsBVPath γ ↔ pathLength γ < ⊤ := by
  exact lt_top_iff_ne_top.symm

/-- The constant path has length zero. -/
theorem pathLength_refl {C : Type*} [PseudoEMetricSpace C] (x : C) :
    pathLength (Path.refl x) = 0 := by
  change eVariationOn ⇑(Path.refl x).extend (Set.Icc 0 1) = 0
  rw [eVariationOn.eq_zero_iff]
  intro a _ b _
  simp only [Path.refl_extend, ContinuousMap.const_apply, edist_self]

/-- Length is additive under concatenation with `Path.trans`. -/
theorem pathLength_trans {C : Type*} [PseudoEMetricSpace C] {x y z : C} (γ₁ : Path x y)
    (γ₂ : Path y z) : pathLength (γ₁.trans γ₂) = pathLength γ₁ + pathLength γ₂ := by
  have himg1 : (fun t : ℝ => 2 * t) '' Set.Icc 0 (1 / 2) = Set.Icc 0 1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      constructor <;> linarith
    · intro hx
      exact ⟨x / 2, ⟨by linarith, by linarith⟩, by ring⟩
  have himg2 : (fun t : ℝ => 2 * t - 1) '' Set.Icc (1 / 2) 1 = Set.Icc 0 1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      constructor <;> linarith
    · intro hx
      exact ⟨(x + 1) / 2, ⟨by linarith, by linarith⟩, by ring⟩
  have hmono1 : MonotoneOn (fun t : ℝ => 2 * t) (Set.Icc 0 (1 / 2)) := by
    intro a _ b _ hab
    change 2 * a ≤ 2 * b
    linarith
  have hmono2 : MonotoneOn (fun t : ℝ => 2 * t - 1) (Set.Icc (1 / 2) 1) := by
    intro a _ b _ hab
    change 2 * a - 1 ≤ 2 * b - 1
    linarith
  have heq1 : Set.EqOn ⇑(γ₁.trans γ₂).extend (⇑γ₁.extend ∘ fun t : ℝ => 2 * t)
      (Set.Icc 0 (1 / 2)) := by
    intro t ht
    exact Path.extend_trans_of_le_half γ₁ γ₂ ht.2
  have heq2 : Set.EqOn ⇑(γ₁.trans γ₂).extend (⇑γ₂.extend ∘ fun t : ℝ => 2 * t - 1)
      (Set.Icc (1 / 2) 1) := by
    intro t ht
    exact Path.extend_trans_of_half_le γ₁ γ₂ ht.1
  have h1 : eVariationOn ⇑(γ₁.trans γ₂).extend (Set.Icc 0 (1 / 2))
      = eVariationOn ⇑γ₁.extend (Set.Icc 0 1) := by
    calc eVariationOn ⇑(γ₁.trans γ₂).extend (Set.Icc 0 (1 / 2))
        = eVariationOn (⇑γ₁.extend ∘ fun t : ℝ => 2 * t) (Set.Icc 0 (1 / 2)) :=
          eVariationOn.eq_of_eqOn heq1
      _ = eVariationOn ⇑γ₁.extend ((fun t : ℝ => 2 * t) '' Set.Icc 0 (1 / 2)) :=
          eVariationOn.comp_eq_of_monotoneOn _ _ hmono1
      _ = eVariationOn ⇑γ₁.extend (Set.Icc 0 1) := by rw [himg1]
  have h2 : eVariationOn ⇑(γ₁.trans γ₂).extend (Set.Icc (1 / 2) 1)
      = eVariationOn ⇑γ₂.extend (Set.Icc 0 1) := by
    calc eVariationOn ⇑(γ₁.trans γ₂).extend (Set.Icc (1 / 2) 1)
        = eVariationOn (⇑γ₂.extend ∘ fun t : ℝ => 2 * t - 1) (Set.Icc (1 / 2) 1) :=
          eVariationOn.eq_of_eqOn heq2
      _ = eVariationOn ⇑γ₂.extend ((fun t : ℝ => 2 * t - 1) '' Set.Icc (1 / 2) 1) :=
          eVariationOn.comp_eq_of_monotoneOn _ _ hmono2
      _ = eVariationOn ⇑γ₂.extend (Set.Icc 0 1) := by rw [himg2]
  have hadd : eVariationOn ⇑(γ₁.trans γ₂).extend (Set.univ ∩ Set.Icc 0 (1 / 2))
      + eVariationOn ⇑(γ₁.trans γ₂).extend (Set.univ ∩ Set.Icc (1 / 2) 1)
      = eVariationOn ⇑(γ₁.trans γ₂).extend (Set.univ ∩ Set.Icc 0 1) :=
    eVariationOn.Icc_add_Icc _ (by norm_num) (by norm_num) (Set.mem_univ _)
  simp only [Set.univ_inter] at hadd
  change eVariationOn ⇑(γ₁.trans γ₂).extend (Set.Icc 0 1)
    = eVariationOn ⇑γ₁.extend (Set.Icc 0 1) + eVariationOn ⇑γ₂.extend (Set.Icc 0 1)
  rw [← hadd, h1, h2]

/-- The concatenation of two finite-variation paths has finite variation. -/
theorem IsBVPath.trans {C : Type*} [PseudoEMetricSpace C] {x y z : C} {γ₁ : Path x y}
    {γ₂ : Path y z} (h₁ : IsBVPath γ₁) (h₂ : IsBVPath γ₂) : IsBVPath (γ₁.trans γ₂) := by
  rw [isBVPath_iff_pathLength_lt_top] at h₁ h₂ ⊢
  rw [pathLength_trans]
  exact ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩

/-- A straight segment has length the distance between its endpoints. -/
theorem pathLength_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) :
    pathLength (Path.segment u v) = edist u v := by
  set lm : ℝ → E := ⇑(AffineMap.lineMap (k := ℝ) (V1 := E) u v) with hlm
  have hcongr : eVariationOn ⇑(Path.segment u v).extend (Set.Icc 0 1)
      = eVariationOn lm (Set.Icc 0 1) := by
    apply eVariationOn.eq_of_eqOn
    intro t ht
    exact Path.eqOn_extend_segment u v ht
  change eVariationOn ⇑(Path.segment u v).extend (Set.Icc 0 1) = edist u v
  rw [hcongr]
  apply le_antisymm
  · unfold eVariationOn
    apply iSup_le
    rintro ⟨n, w, hw, hws⟩
    have hdiff : ∀ s t : ℝ, lm s - lm t = (s - t) • (v - u) := by
      intro s t
      simp only [hlm, AffineMap.lineMap_apply_module', sub_smul]
      abel
    have hnorm : ENNReal.ofReal ‖v - u‖ = edist u v := by
      rw [edist_comm, edist_dist, dist_eq_norm]
    have hterm : ∀ i ∈ Finset.range n, edist (lm (w (i + 1))) (lm (w i))
        = ENNReal.ofReal (w (i + 1) - w i) * edist u v := by
      intro i _
      have hle : w i ≤ w (i + 1) := hw (Nat.le_succ i)
      have hnn : (0:ℝ) ≤ w (i + 1) - w i := sub_nonneg.mpr hle
      rw [edist_dist, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn,
        ENNReal.ofReal_mul hnn, hnorm]
    have hnn' : ∀ i ∈ Finset.range n, (0:ℝ) ≤ w (i + 1) - w i := by
      intro i _
      exact sub_nonneg.mpr (hw (Nat.le_succ i))
    have hof : (∑ i ∈ Finset.range n, ENNReal.ofReal (w (i + 1) - w i))
        = ENNReal.ofReal (∑ i ∈ Finset.range n, (w (i + 1) - w i)) :=
      (ENNReal.ofReal_sum_of_nonneg hnn').symm
    have hsum : (∑ i ∈ Finset.range n, edist (lm (w (i + 1))) (lm (w i)))
        = ENNReal.ofReal (w n - w 0) * edist u v := by
      calc (∑ i ∈ Finset.range n, edist (lm (w (i + 1))) (lm (w i)))
          = ∑ i ∈ Finset.range n, (ENNReal.ofReal (w (i + 1) - w i) * edist u v) :=
            Finset.sum_congr rfl hterm
        _ = (∑ i ∈ Finset.range n, ENNReal.ofReal (w (i + 1) - w i)) * edist u v :=
            (Finset.sum_mul _ _ _).symm
        _ = ENNReal.ofReal (∑ i ∈ Finset.range n, (w (i + 1) - w i)) * edist u v := by
            rw [hof]
        _ = ENNReal.ofReal (w n - w 0) * edist u v := by
            rw [Finset.sum_range_sub]
    rw [hsum]
    have hbound : w n - w 0 ≤ (1:ℝ) := by
      have h0 := (hws 0).1
      have h1 := (hws n).2
      linarith
    have hle1 : ENNReal.ofReal (w n - w 0) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hbound
    calc ENNReal.ofReal (w n - w 0) * edist u v ≤ 1 * edist u v :=
          mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = edist u v := one_mul _
  · have e0 : lm 0 = u := by simp only [hlm, AffineMap.lineMap_apply_zero]
    have e1 : lm 1 = v := by simp only [hlm, AffineMap.lineMap_apply_one]
    have h := eVariationOn.edist_le lm (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    rw [e0, e1] at h
    exact h

/-- A straight segment has finite variation. -/
theorem isBVPath_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) :
    IsBVPath (Path.segment u v) := by
  rw [isBVPath_iff_pathLength_lt_top, pathLength_segment]
  exact edist_lt_top u v

/-- The robust optimum of a point-goal problem (Solovey et al., p. 2): the extended
infimum of the lengths of robust paths. An empty class gives `⊤`; no minimizer is
asserted. -/
noncomputable def PathProblem.robustOptimum {C : Type*} [MetricSpace C]
    (P : PathProblem C) : ℝ≥0∞ :=
  ⨅ (γ : Path P.qI P.qG) (_ : P.IsRobustPath γ), pathLength γ

/-! ## Region-goal problems -/

/-- A region-goal path problem (KF Section 2): a free set, an initial configuration in
it, and a goal region inside it. This general carrier is not by itself a
source-admissible problem; see `SamplingPlanners.SourceBox.IsKFProblem`. -/
structure RegionProblem (C : Type*) [TopologicalSpace C] where
  /-- The free set. -/
  free : Set C
  /-- The initial configuration. -/
  init : C
  /-- The goal region. -/
  goal : Set C
  /-- The initial configuration is free. -/
  init_mem : init ∈ free
  /-- The goal region lies in the free set. -/
  goal_subset : goal ⊆ free

/-- The goal is open relative to the free set, KF's "open subset of `X_free`". This is
the openness condition of the source domain. -/
def RegionProblem.IsGoalRelOpen {C : Type*} [TopologicalSpace C] (P : RegionProblem C) :
    Prop :=
  ∃ U : Set C, IsOpen U ∧ U ∩ P.free = P.goal

/-- An ambient-open goal is open relative to the free set. -/
theorem RegionProblem.isGoalRelOpen_of_isOpen {C : Type*} [TopologicalSpace C]
    {P : RegionProblem C} (h : IsOpen P.goal) : P.IsGoalRelOpen := by
  exact ⟨P.goal, h, Set.inter_eq_self_of_subset_left P.goal_subset⟩

/-- A KF feasible path (Definition 1 and Section 2): starts at `P.init`,
finite total variation, collision free, and ending in the closure of
the goal. -/
def RegionProblem.IsFeasiblePath {C : Type*} [PseudoMetricSpace C] (P : RegionProblem C)
    {y : C} (σ : Path P.init y) : Prop :=
  IsBVPath σ ∧ (∀ t, σ t ∈ P.free) ∧ y ∈ closure P.goal

/-- KF robust feasibility (p. 17): a feasible path with some positive strong clearance.
Feasibility ends in the closure of the goal, while graph success needs the goal itself;
no positivity of a sampling law is asserted. -/
def RegionProblem.RobustlyFeasible {C : Type*} [PseudoMetricSpace C]
    (P : RegionProblem C) : Prop :=
  ∃ (y : C) (σ : Path P.init y), P.IsFeasiblePath σ ∧ ∃ δ > 0, StrongClearance P.free δ σ

/-- The point-goal problem of a goal point. -/
def RegionProblem.pointProblem {C : Type*} [TopologicalSpace C] (P : RegionProblem C)
    {g : C} (hg : g ∈ P.goal) : PathProblem C :=
  ⟨P.free, P.init, g, P.init_mem, P.goal_subset hg⟩

/-- The region problem of a point-goal problem: the goal region is the goal point. -/
def PathProblem.toRegion {C : Type*} [TopologicalSpace C] (P : PathProblem C) :
    RegionProblem C :=
  ⟨P.free, P.qI, {P.qG}, P.qI_mem, Set.singleton_subset_iff.mpr P.qG_mem⟩

/-- A robust point-goal path with finite variation makes the region problem robustly
feasible. -/
theorem PathProblem.toRegion_robustlyFeasible_of_isBVPath {C : Type*} [MetricSpace C]
    {P : PathProblem C} (γ : Path P.qI P.qG) (hbv : IsBVPath γ) (hγ : P.IsRobustPath γ) :
    P.toRegion.RobustlyFeasible := by
  have hsol : PathProblem.IsSolution C P γ := PathProblem.IsRobustPath.isSolution hγ
  obtain ⟨δ, hδ, hsub⟩ := hγ
  obtain ⟨δ', hδ', hclear⟩ :=
    (exists_strongClearance_iff_exists_thickening γ).mpr ⟨δ, hδ, hsub⟩
  exact ⟨P.qG, γ, ⟨hbv, hsol, subset_closure rfl⟩, δ', hδ', hclear⟩

/-- Polygonal interpolation of a path through uniformly close samples. -/
private theorem poly_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (γ : Path x y) {δ : ℝ} (hδ : 0 < δ) (η : ℝ)
    (huc : ∀ a b : unitInterval, dist a b < η → dist (γ a) (γ b) < δ / 2)
    (n : ℕ) (hn : 0 < n) (hnη : (n : ℝ)⁻¹ < η) :
    ∃ σ : Path x y, IsBVPath σ ∧
      Set.range σ ⊆ Metric.thickening (δ / 2) (Set.range γ) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmem : ∀ k : ℕ, min ((k : ℝ) / n) 1 ∈ Set.Icc (0 : ℝ) 1 :=
    fun k => ⟨le_min (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)) zero_le_one,
      min_le_right _ _⟩
  set T : ℕ → unitInterval := fun k => ⟨min ((k : ℝ) / n) 1, hmem k⟩
  have hTk : ∀ k : ℕ, T k = ⟨min ((k : ℝ) / n) 1, hmem k⟩ := fun k => rfl
  have hTval : ∀ k : ℕ, k ≤ n → ((T k) : ℝ) = (k : ℝ) / n := by
    intro k hk
    rw [hTk]
    exact min_eq_left (div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg n))
  have hdist : ∀ k : ℕ, k + 1 ≤ n → dist (T k) (T (k + 1)) < η := by
    intro k hk
    have hk1 : k ≤ n := Nat.le_of_succ_le hk
    have e : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by simp
    have h1 : (k : ℝ) / n - ((k + 1 : ℕ) : ℝ) / n = -((n : ℝ)⁻¹) := by
      rw [e, add_div, one_div]
      ring
    rw [Subtype.dist_eq, Real.dist_eq, hTval k hk1, hTval (k + 1) hk, h1, abs_neg,
      abs_of_pos (inv_pos.mpr hn0)]
    exact hnη
  have hseg : ∀ k : ℕ, k + 1 ≤ n →
      Set.range (Path.segment (γ (T k)) (γ (T (k + 1)))) ⊆
        Metric.thickening (δ / 2) (Set.range γ) := by
    intro k hk
    have hclose : dist (γ (T k)) (γ (T (k + 1))) < δ / 2 := huc _ _ (hdist k hk)
    have hball : segment ℝ (γ (T k)) (γ (T (k + 1))) ⊆
        Metric.ball (γ (T (k + 1))) (δ / 2) :=
      (convex_ball (γ (T (k + 1))) (δ / 2)).segment_subset (Metric.mem_ball.mpr hclose)
        (Metric.mem_ball_self hδ2)
    rw [Path.range_segment]
    exact hball.trans (Metric.ball_subset_thickening (Set.mem_range_self (T (k + 1))) (δ / 2))
  have key : ∀ m : ℕ, m ≤ n → ∃ σ : Path (γ (T 0)) (γ (T m)), IsBVPath σ ∧
      Set.range σ ⊆ Metric.thickening (δ / 2) (Set.range γ) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Path.refl _, ?_, ?_⟩
      · rw [isBVPath_iff_pathLength_lt_top, pathLength_refl]
        exact ENNReal.zero_lt_top
      · intro z hz
        obtain ⟨t, ht⟩ := hz
        rw [← ht, Path.refl_apply]
        exact Metric.self_subset_thickening hδ2 _ (Set.mem_range_self (T 0))
    | succ m ih =>
      intro hmn
      obtain ⟨σ, hbv, hsub⟩ := ih (Nat.le_of_succ_le hmn)
      refine ⟨σ.trans (Path.segment (γ (T m)) (γ (T (m + 1)))),
        hbv.trans (isBVPath_segment (γ (T m)) (γ (T (m + 1)))), ?_⟩
      rw [Path.trans_range]
      exact Set.union_subset hsub (hseg m hmn)
  obtain ⟨σ, hbv, hrange⟩ := key n le_rfl
  have hT0 : T 0 = 0 := by
    have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    apply Subtype.ext
    rw [hTval 0 (Nat.zero_le n), h0]
    simp
  have hTn : T n = 1 := by
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    apply Subtype.ext
    rw [hTval n le_rfl, h1]
    exact div_self (by exact_mod_cast ne_of_gt hn)
  have hx : x = γ (T 0) := by
    rw [hT0]
    exact γ.source'.symm
  have hy : y = γ (T n) := by
    rw [hTn]
    exact γ.target'.symm
  exact ⟨Path.cast σ hx hy, hbv, hrange⟩

/-- In a real normed space a robustly feasible point-goal problem has a robust path of
finite variation: a polygonal interpolation of a robust path with a smaller radius. -/
theorem PathProblem.RobustlyFeasible.exists_isBVPath_isRobustPath {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : PathProblem E} (h : P.RobustlyFeasible) :
    ∃ γ : Path P.qI P.qG, IsBVPath γ ∧ P.IsRobustPath γ := by
  obtain ⟨γ, δ, hδ, -, hsub⟩ := h
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hγuc : UniformContinuous γ :=
    CompactSpace.uniformContinuous_of_continuous γ.continuous
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.mp hγuc (δ / 2) hδ2
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
  have hnη : (((k + 1 : ℕ)) : ℝ)⁻¹ < η := by
    have e : (((k + 1 : ℕ)) : ℝ) = (k : ℝ) + 1 := by simp
    rw [e, ← one_div]
    exact hk
  obtain ⟨σ, hbv, hrange⟩ :=
    poly_exists γ hδ η (fun a b hab => huc hab) (k + 1) (Nat.succ_pos k) hnη
  refine ⟨σ, hbv, δ / 2, hδ2, ?_⟩
  intro z hz
  obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.mp hz
  obtain ⟨v, hv, hwv⟩ := Metric.mem_thickening_iff.mp (hrange hw)
  apply hsub
  rw [Metric.mem_thickening_iff]
  refine ⟨v, hv, ?_⟩
  calc dist z v ≤ dist z w + dist w v := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add hzw hwv
    _ = δ := add_halves δ

/-- In a real normed space, native point-goal robust feasibility gives KF robust
feasibility of the region problem. -/
theorem PathProblem.RobustlyFeasible.toRegion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : PathProblem E} (h : P.RobustlyFeasible) :
    P.toRegion.RobustlyFeasible := by
  obtain ⟨γ, hbv, hγ⟩ := PathProblem.RobustlyFeasible.exists_isBVPath_isRobustPath h
  exact PathProblem.toRegion_robustlyFeasible_of_isBVPath γ hbv hγ

/-- In a real normed space, a robustly feasible region problem has a goal point `g` in
the goal itself (not only in its closure) whose point-goal problem is robustly feasible,
with a finite-variation path of positive strong clearance ending at `g`. -/
theorem RegionProblem.RobustlyFeasible.exists_pathProblem {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : RegionProblem E} (h : P.RobustlyFeasible) :
    ∃ (g : E) (hg : g ∈ P.goal), (P.pointProblem hg).RobustlyFeasible ∧
      ∃ γ : Path P.init g, IsBVPath γ ∧ ∃ δ > 0, StrongClearance P.free δ γ := by
  obtain ⟨y, σ, ⟨hbv, -, hgoal⟩, δ, hδ, hclear⟩ := h
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hle : δ / 2 ≤ δ := half_le_self (le_of_lt hδ)
  obtain ⟨g, hgmem, hdist⟩ := Metric.mem_closure_iff.mp hgoal (δ / 2) hδ2
  have hσ1 : σ 1 = y := σ.target'
  have hy : y ∈ deltaInterior P.free δ := by
    rw [← hσ1]
    exact hclear 1
  obtain ⟨-, hball⟩ := hy
  have hgy : dist g y ≤ δ / 2 := by
    rw [dist_comm]
    exact le_of_lt hdist
  have hsegball : segment ℝ y g ⊆ Metric.closedBall y (δ / 2) :=
    (convex_closedBall y (δ / 2)).segment_subset (Metric.mem_closedBall_self (le_of_lt hδ2))
      (Metric.mem_closedBall.mpr hgy)
  have hclear2 : StrongClearance P.free (δ / 2) (σ.trans (Path.segment y g)) := by
    intro t
    have hmem : (σ.trans (Path.segment y g)) t ∈
        Set.range σ ∪ Set.range (Path.segment y g) := by
      rw [← Path.trans_range]
      exact Set.mem_range_self t
    rcases hmem with hσ | hseg
    · obtain ⟨s, hs⟩ := hσ
      rw [← hs]
      exact StrongClearance.mono hle hclear s
    · rw [Path.range_segment] at hseg
      have hballt : (σ.trans (Path.segment y g)) t ∈ Metric.closedBall y (δ / 2) :=
        hsegball hseg
      have hself : dist ((σ.trans (Path.segment y g)) t) y ≤ δ / 2 :=
        Metric.mem_closedBall.mp hballt
      refine ⟨?_, ?_⟩
      · exact hball (Metric.closedBall_subset_closedBall hle hballt)
      · intro z hz
        apply hball
        rw [Metric.mem_closedBall] at hz ⊢
        calc dist z y ≤ dist z ((σ.trans (Path.segment y g)) t) +
              dist ((σ.trans (Path.segment y g)) t) y := dist_triangle _ _ _
          _ ≤ δ / 2 + δ / 2 := add_le_add hz hself
          _ = δ := add_halves δ
  have hbvτ : IsBVPath (σ.trans (Path.segment y g)) := hbv.trans (isBVPath_segment y g)
  obtain ⟨δ', hδ', hsub'⟩ :=
    (exists_strongClearance_iff_exists_thickening _).mp ⟨δ / 2, hδ2, hclear2⟩
  refine ⟨g, hgmem, ⟨σ.trans (Path.segment y g), δ', hδ', fun t => (hclear2 t).1, hsub'⟩,
    σ.trans (Path.segment y g), hbvτ, δ / 2, hδ2, hclear2⟩

/-- An ambient-open goal of a robustly feasible problem has positive mass
under every open-positive measure. A restricted law need not be
open-positive on the ambient space (a box law is not); see
`SamplingPlanners.SourceBox.IsKFProblem.euclidLaw_goal_pos`. -/
theorem RegionProblem.RobustlyFeasible.measure_goal_pos {C : Type*} [MetricSpace C]
    [MeasurableSpace C] {P : RegionProblem C} (h : P.RobustlyFeasible)
    (hopen : IsOpen P.goal) (μ : Measure C) [μ.IsOpenPosMeasure] : 0 < μ P.goal := by
  obtain ⟨_y, -, ⟨-, -, hyclos⟩, -, -, -⟩ := h
  refine IsOpen.measure_pos μ hopen ?_
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty.mp hne, closure_empty] at hyclos
  exact Set.notMem_empty _ hyclos

/-- A robustly feasible problem whose goal is open relative to the free set contains an
open ball of positive radius in its goal: near a strongly clear feasible endpoint the
free set contains a closed ball. -/
theorem RegionProblem.RobustlyFeasible.exists_ball_subset_goal {C : Type*} [MetricSpace C]
    {P : RegionProblem C} (h : P.RobustlyFeasible) (hrel : P.IsGoalRelOpen) :
    ∃ (g : C) (r : ℝ), 0 < r ∧ Metric.ball g r ⊆ P.goal := by
  obtain ⟨y, σ, ⟨-, -, hyclos⟩, δ, hδ, hclear⟩ := h
  obtain ⟨U, hUopen, hUeq⟩ := hrel
  have hball : Metric.closedBall y δ ⊆ P.free := by
    have h1 := (hclear 1).2
    rwa [σ.target] at h1
  obtain ⟨g, hggoal, hgdist⟩ := Metric.mem_closure_iff.mp hyclos (δ / 2) (by linarith)
  have hgU : g ∈ U := by
    have hmem : g ∈ U ∩ P.free := by
      rw [hUeq]
      exact hggoal
    exact hmem.1
  obtain ⟨r1, hr1, hr1sub⟩ := Metric.isOpen_iff.mp hUopen g hgU
  refine ⟨g, min r1 (δ / 2), lt_min hr1 (by linarith : (0 : ℝ) < δ / 2), ?_⟩
  intro z hz
  have hdist : dist z g < δ / 2 :=
    lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)
  have hgy : dist g y < δ / 2 := by
    rw [dist_comm g y]
    exact hgdist
  have hle : dist z y ≤ δ := by
    have htri : dist z y ≤ dist z g + dist g y := dist_triangle _ _ _
    linarith
  have h1 : z ∈ U := hr1sub (Metric.ball_subset_ball (min_le_left _ _) hz)
  have h2 : z ∈ P.free := hball (Metric.mem_closedBall.mpr hle)
  rw [← hUeq]
  exact ⟨h1, h2⟩

/-- Lebesgue measure restricted to the free set of a Euclidean problem and normalized. It is a
probability measure, the uniform law of KF's `SampleFree` samples, when `P.free` has positive
finite volume, as on source problems (`SourceBox.isProbabilityMeasure_freeLaw`); otherwise it
is the zero measure. -/
noncomputable def RegionProblem.freeLaw {d : ℕ} (P : RegionProblem (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.cond volume P.free

end Cslib.Planning.MotionPlanning

namespace Cslib.Planning.MotionPlanning.SamplingPlanners

/-! ## Oracle semantics -/

/-- Filter faithfulness: the collision test accepts exactly the points of `F`. An
always-true filter is not faithful to a proper free set. -/
def Oracles.FilterFaithful {C : Type} (O : Oracles C) (F : Set C) : Prop :=
  ∀ x, O.free x = true ↔ x ∈ F

/-- Geometric link soundness: the straight segment of an accepted link lies in `F`. -/
def Oracles.LinkSound {E : Type} [AddCommGroup E] [Module ℝ E] (O : Oracles E)
    (F : Set E) : Prop :=
  ∀ u v, O.link u v = true → segment ℝ u v ⊆ F

/-- Geometric link completeness: a link whose straight segment lies in `F` is accepted. -/
def Oracles.LinkComplete {E : Type} [AddCommGroup E] [Module ℝ E] (O : Oracles E)
    (F : Set E) : Prop :=
  ∀ u v, segment ℝ u v ⊆ F → O.link u v = true

/-- The exact free and link bundle of KF's straight-line model: a faithful filter and a
sound and complete straight-line local planner. It is one specialization, not a
requirement on every source model, and it implies nothing about nearest-vertex
selection, steering or costs. -/
structure OraclesFaithful {E : Type} [AddCommGroup E] [Module ℝ E] (O : Oracles E)
    (F : Set E) : Prop where
  /-- The collision test is faithful to `F`. -/
  filter : O.FilterFaithful F
  /-- Accepted links are straight segments in `F`. -/
  linkSound : O.LinkSound F
  /-- Straight segments in `F` are accepted. -/
  linkComplete : O.LinkComplete F

/-! ## Local-planner acceptance of native edges -/

/-- RRT auxiliary keeps the link invariant. -/
private theorem rrtAux_link_mem {C : Type} [DecidableEq C] (O : Oracles C)
    (start : C) (samples : List C) (verts : List C) (edges : List (C × C))
    (hall : ∀ e ∈ edges, O.link e.1 e.2 = true) (e : C × C)
    (hmem : e ∈ (rrtAux O start samples verts edges).2) :
    O.link e.1 e.2 = true := by
  induction samples generalizing verts edges with
  | nil =>
    rw [rrtAux_nil] at hmem
    exact hall e hmem
  | cons s ss ih =>
    rw [rrtAux_cons] at hmem
    split_ifs at hmem with hc
    · obtain ⟨_, _, hlink, _⟩ := hc
      refine ih _ _ ?_ hmem
      intro e' he'
      obtain rfl | hmem' := List.mem_cons.mp he'
      · exact hlink
      · exact hall e' hmem'
    · exact ih verts edges hall hmem

/-- Every RRT edge was accepted by the local planner. -/
theorem rrt_edge_link {C : Type} [DecidableEq C] (O : Oracles C) (start : C)
    (samples : List C) {u v : C} (h : (u, v) ∈ (rrt O start samples).2) :
    O.link u v = true := by
  simp only [rrt] at h
  have hempty : ∀ e ∈ ([] : List (C × C)), O.link e.1 e.2 = true := by
    intro e he
    exact absurd he List.not_mem_nil
  exact rrtAux_link_mem O start samples [start] [] hempty (u, v) h

/-- Rewiring keeps the link invariant. -/
private theorem rewireAux_link_mem {S : Type} [DecidableEq S] (O : Oracles S)
    (costs : List (S × Int × Nat)) (radiusOf : ℕ → ℚ) (n : ℕ)
    (forbid : List S) (start s p : S) (ws : List S) (edges : List (S × S))
    (hall : ∀ e ∈ edges, O.link e.1 e.2 = true) (e : S × S)
    (hmem : e ∈ rewireAux O costs radiusOf n forbid start s p ws edges) :
    O.link e.1 e.2 = true := by
  induction ws generalizing costs edges with
  | nil =>
    rw [rewireAux_nil] at hmem
    exact hall e hmem
  | cons w ws ih =>
    rw [rewireAux_cons] at hmem
    split_ifs at hmem with hc
    · obtain ⟨_, _, _, _, _, hlink, _⟩ := hc
      refine ih _ _ ?_ hmem
      intro e' he'
      obtain ⟨u, v⟩ := e'
      obtain ⟨hmem', _⟩ | ⟨rfl, rfl, _⟩ :=
        (mem_replaceParent edges s w u v).mp he'
      · exact hall (u, v) hmem'
      · exact hlink
    · exact ih costs edges hall hmem

/-- One star extension keeps the link invariant. -/
private theorem extendStar_link_mem {S : Type} [DecidableEq S] (O : Oracles S)
    (verts : List S) (edges : List (S × S))
    (costs : List (S × (Int × Nat))) (radiusOf : ℕ → ℚ) (start s : S)
    (hall : ∀ e ∈ edges, O.link e.1 e.2 = true) (e : S × S)
    (hmem : e ∈ (extendStar O verts edges costs radiusOf start s).2.1) :
    O.link e.1 e.2 = true := by
  simp only [extendStar] at hmem
  split_ifs at hmem with hc
  · cases hcp : chooseParent O verts costs radiusOf (nearest O verts start s)
        (O.steer (nearest O verts start s) s) with
    | none =>
      simp only [hcp] at hmem
      exact hall e hmem
    | some p =>
      simp only [hcp] at hmem
      have hmemC : p ∈ candidates O verts radiusOf (nearest O verts start s)
          (O.steer (nearest O verts start s) s) :=
        chooseParent_mem O verts costs radiusOf _ _ p hcp
      obtain ⟨_, hlink, _⟩ := (mem_candidates O verts radiusOf _ _ _).mp hmemC
      refine rewireAux_link_mem _ _ _ _ _ _ _ _ _ _ ?_ _ hmem
      intro e' he'
      obtain rfl | hmem' := List.mem_cons.mp he'
      · exact hlink
      · exact hall e' hmem'
  · exact hall e hmem

/-- Star auxiliary keeps the link invariant. -/
private theorem rrtStarAux_link_mem {S : Type} [DecidableEq S] (O : Oracles S)
    (radiusOf : ℕ → ℚ) (start : S) (verts : List S) (edges : List (S × S))
    (costs : List (S × (Int × Nat))) (samples : List S)
    (hall : ∀ e ∈ edges, O.link e.1 e.2 = true) (e : S × S)
    (hmem : e ∈ (rrtStarAux O radiusOf start verts edges costs samples).2.1) :
    O.link e.1 e.2 = true := by
  induction samples generalizing verts edges costs with
  | nil =>
    rw [rrtStarAux_nil] at hmem
    exact hall e hmem
  | cons s ss ih =>
    rw [rrtStarAux_cons] at hmem
    generalize heq : extendStar O verts edges costs radiusOf start s = t at hmem
    obtain ⟨v', e', c'⟩ := t
    simp only [] at hmem
    have hall' : ∀ e₀ ∈ e', O.link e₀.1 e₀.2 = true := by
      intro e₀ he₀
      have hmem0 : e₀ ∈ (extendStar O verts edges costs radiusOf start s).2.1 := by
        rw [heq]
        exact he₀
      exact extendStar_link_mem O verts edges costs radiusOf start s hall e₀ hmem0
    exact ih v' e' c' hall' hmem

/-- Every RRT* edge was accepted by the local planner, when it was inserted or rewired. -/
theorem rrtStar_edge_link {S : Type} [DecidableEq S] (O : Oracles S) (radiusOf : ℕ → ℚ)
    (start : S) (samples : List S) {u v : S}
    (h : (u, v) ∈ (rrtStar O radiusOf start samples).2.1) : O.link u v = true := by
  simp only [rrtStar] at h
  have hempty : ∀ e ∈ ([] : List (S × S)), O.link e.1 e.2 = true := by
    intro e he
    exact absurd he List.not_mem_nil
  exact rrtStarAux_link_mem O radiusOf start [start] [] _ samples hempty (u, v) h

/-- With a sound local planner, every sPRM edge segment lies in `F`. -/
theorem sprmEdges_segment_subset {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {O : Oracles E} {F : Set E} (hL : O.LinkSound F) (start : E) (samples : List E) :
    ∀ e ∈ sprmEdges O start samples, segment ℝ e.1 e.2 ⊆ F := by
  intro e he
  have hmem : (e.1, e.2) ∈ sprmEdges O start samples := by
    rw [Prod.mk.eta]
    exact he
  obtain ⟨_, _, _, hlink, _⟩ := (sprmEdges_mem O start samples e.1 e.2 hmem).2.2
  exact hL e.1 e.2 hlink

/-- With a sound local planner, every PRM* edge segment lies in `F`. -/
theorem prmStarEdges_segment_subset {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {O : Oracles E} {F : Set E} (hL : O.LinkSound F) (radiusOf : ℕ → ℚ) (start : E)
    (samples : List E) :
    ∀ e ∈ prmStarEdges O radiusOf start samples, segment ℝ e.1 e.2 ⊆ F := by
  intro e he
  have hmem : (e.1, e.2) ∈ prmStarEdges O radiusOf start samples := by
    rw [Prod.mk.eta]
    exact he
  obtain ⟨_, _, _, hlink, _⟩ :=
    (prmStarEdges_mem O radiusOf start samples e.1 e.2 hmem).2.2
  exact hL e.1 e.2 hlink

/-- With a sound local planner, every RRT edge segment lies in `F`. -/
theorem rrt_edges_segment_subset {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {O : Oracles E} {F : Set E} (hL : O.LinkSound F) (start : E) (samples : List E) :
    ∀ e ∈ (rrt O start samples).2, segment ℝ e.1 e.2 ⊆ F := by
  intro e he
  have hmem : (e.1, e.2) ∈ (rrt O start samples).2 := by
    rw [Prod.mk.eta]
    exact he
  have hlink := rrt_edge_link O start samples hmem
  exact hL e.1 e.2 hlink

/-- With a sound local planner, every RRT* edge segment lies in `F`. -/
theorem rrtStar_edges_segment_subset {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {O : Oracles E} {F : Set E} (hL : O.LinkSound F) (radiusOf : ℕ → ℚ) (start : E)
    (samples : List E) :
    ∀ e ∈ (rrtStar O radiusOf start samples).2.1, segment ℝ e.1 e.2 ⊆ F := by
  intro e he
  have hmem : (e.1, e.2) ∈ (rrtStar O radiusOf start samples).2.1 := by
    rw [Prod.mk.eta]
    exact he
  have hlink := rrtStar_edge_link O radiusOf start samples hmem
  exact hL e.1 e.2 hlink

/-! ## Graph success -/

/-- A planner graph: a vertex list and a directed edge list. -/
abbrev PlannerGraph (C : Type) : Type := List C × List (C × C)

/-- Graph success (KF Definition 14): some vertex of `V` in `goal` itself (not its
closure) is reached from `start` by a directed native path over `E`; the zero-edge path
counts when `start` is such a vertex. -/
def GoalReached {C : Type} (V : List C) (E : List (C × C)) (start : C) (goal : Set C) :
    Prop :=
  ∃ v ∈ V, v ∈ goal ∧ ∃ k, Nonempty (PPath E start v k)

/-- The vertices reachable from `start` along the directed edges `E`, by a bounded
breadth-first fold of `E.length + 1` rounds. -/
def reachableFrom {C : Type} [DecidableEq C] (E : List (C × C)) (start : C) : List C :=
  (fun R : List C => (R ++ (E.filter fun e => decide (e.1 ∈ R)).map Prod.snd).dedup)^[
    E.length + 1] [start]

/-- The bounded fold finds exactly the vertices reached by directed native paths. -/
theorem mem_reachableFrom_iff {C : Type} [DecidableEq C] (E : List (C × C)) (start v : C) :
    v ∈ reachableFrom E start ↔ ∃ k, Nonempty (PPath E start v k) := by
  let step : List C → List C :=
    fun R => (R ++ (E.filter fun e => decide (e.1 ∈ R)).map Prod.snd).dedup
  have hEq : reachableFrom E start = (step)^[E.length + 1] [start] := rfl
  have hzero : (step)^[0] [start] = [start] := rfl
  have hstep : ∀ R : List C, ∀ v : C,
      v ∈ step R ↔ v ∈ R ∨ ∃ w, w ∈ R ∧ (w, v) ∈ E := by
    intro R v
    change v ∈ (R ++ (E.filter fun e => decide (e.1 ∈ R)).map Prod.snd).dedup ↔
      v ∈ R ∨ ∃ w, w ∈ R ∧ (w, v) ∈ E
    simp only [List.mem_dedup, List.mem_append, List.mem_map, List.mem_filter]
    constructor
    · rintro (h | ⟨e, ⟨hmemE, hdec⟩, heq⟩)
      · exact Or.inl h
      · have hw : e.1 ∈ R := of_decide_eq_true hdec
        have he : (e.1, v) = e := by rw [← heq, Prod.mk.eta]
        refine Or.inr ⟨e.1, hw, ?_⟩
        rw [he]
        exact hmemE
    · rintro (h | ⟨w, hw, hmem⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(w, v), ⟨hmem, decide_eq_true_eq.mpr hw⟩, rfl⟩
  have hcomp : ∀ (u v : C) (k : ℕ) (p : PPath E u v k), v ∈ (step)^[k] [u] := by
    intro u v k p
    induction p with
    | refl =>
      have hx : (step)^[0] [u] = [u] := rfl
      rw [hx, List.mem_singleton]
    | step _p hmem ih =>
      rw [Function.iterate_succ_apply', hstep]
      exact Or.inr ⟨_, ih, hmem⟩
  have hsound : ∀ n : ℕ, ∀ v : C, v ∈ (step)^[n] [start] →
      ∃ k, Nonempty (PPath E start v k) := by
    intro n
    induction n with
    | zero =>
      intro v h
      rw [hzero, List.mem_singleton] at h
      rw [h]
      exact ⟨0, ⟨PPath.refl start⟩⟩
    | succ n ih =>
      intro v h
      rw [Function.iterate_succ_apply', hstep] at h
      obtain h | ⟨w, hw, hmem⟩ := h
      · exact ih v h
      · obtain ⟨k, ⟨p⟩⟩ := ih w hw
        exact ⟨k + 1, ⟨PPath.step p hmem⟩⟩
  have hsub1 : ∀ R : List C, ∀ v : C, v ∈ R → v ∈ step R := by
    intro R v h
    rw [hstep]
    exact Or.inl h
  have hmono : ∀ i j : ℕ, i ≤ j → ∀ v : C, v ∈ (step)^[i] [start] →
      v ∈ (step)^[j] [start] := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base =>
      intro v h
      exact h
    | succ j _hij ih =>
      intro v h
      rw [Function.iterate_succ_apply']
      exact hsub1 _ _ (ih v h)
  have hcongr : ∀ R R' : List C, (∀ v : C, v ∈ R ↔ v ∈ R') → ∀ v : C,
      v ∈ step R ↔ v ∈ step R' := by
    intro R R' h v
    rw [hstep, hstep]
    constructor
    · rintro (hx | ⟨w, hw, hmem⟩)
      · exact Or.inl ((h v).mp hx)
      · exact Or.inr ⟨w, (h w).mp hw, hmem⟩
    · rintro (hx | ⟨w, hw, hmem⟩)
      · exact Or.inl ((h v).mpr hx)
      · exact Or.inr ⟨w, (h w).mpr hw, hmem⟩
  have hnodstep : ∀ R : List C, (step R).Nodup := by
    intro R
    change ((R ++ (E.filter fun e => decide (e.1 ∈ R)).map Prod.snd).dedup).Nodup
    exact List.nodup_dedup _
  have hnod : ∀ n : ℕ, ((step)^[n] [start]).Nodup := by
    intro n
    induction n with
    | zero =>
      rw [hzero]
      exact List.nodup_singleton _
    | succ n _ih =>
      rw [Function.iterate_succ_apply']
      exact hnodstep _
  have hmem : ∀ n : ℕ, ∀ v : C, v ∈ (step)^[n] [start] →
      v ∈ start :: E.map Prod.snd := by
    intro n
    induction n with
    | zero =>
      intro v h
      rw [hzero, List.mem_singleton] at h
      rw [h, List.mem_cons]
      exact Or.inl rfl
    | succ n ih =>
      intro v h
      rw [Function.iterate_succ_apply', hstep] at h
      obtain h | ⟨w, _, hmem⟩ := h
      · exact ih v h
      · simp only [List.mem_cons, List.mem_map]
        exact Or.inr ⟨(w, v), hmem, rfl⟩
  have hlen : ∀ n : ℕ, ((step)^[n] [start]).length ≤ E.length + 1 := by
    intro n
    have hsub : ((step)^[n] [start]).toFinset ⊆
        (start :: E.map Prod.snd).toFinset := by
      intro v h
      simp only [List.mem_toFinset] at h ⊢
      exact hmem n v h
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (hnod n)] at hcard
    have hle : (start :: E.map Prod.snd).toFinset.card ≤ E.length + 1 := by
      have h0 := List.toFinset_card_le (start :: E.map Prod.snd)
      rw [List.length_cons, List.length_map] at h0
      exact h0
    exact le_trans hcard hle
  have hfinset : ∀ s t : List C, s.Nodup → t.Nodup → (∀ v : C, v ∈ s → v ∈ t) →
      t.length ≤ s.length → ∀ v : C, v ∈ t → v ∈ s := by
    intro s t hs ht hsub hle v h
    have hsub' : s.toFinset ⊆ t.toFinset := by
      intro x hx
      simp only [List.mem_toFinset] at hx ⊢
      exact hsub x hx
    have hcard : t.toFinset.card ≤ s.toFinset.card := by
      rw [List.toFinset_card_of_nodup hs, List.toFinset_card_of_nodup ht]
      exact hle
    have heq : s.toFinset = t.toFinset := Finset.eq_of_subset_of_card_le hsub' hcard
    have hmem' : v ∈ s.toFinset := by
      rw [heq]
      simp only [List.mem_toFinset]
      exact h
    simp only [List.mem_toFinset] at hmem'
    exact hmem'
  have hstab : ∃ i, i ≤ E.length ∧ ∀ v : C, v ∈ (step)^[i + 1] [start] →
      v ∈ (step)^[i] [start] := by
    by_contra hcon
    have hcon' : ∀ i, i ≤ E.length → ∃ v : C, v ∈ (step)^[i + 1] [start] ∧
        v ∉ (step)^[i] [start] := by
      intro i hi
      by_contra hc
      push Not at hc
      exact hcon ⟨i, hi, hc⟩
    have hgrowth : ∀ j, j ≤ E.length + 1 → j + 1 ≤ ((step)^[j] [start]).length := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [hzero, List.length_singleton]
      | succ j ih =>
        intro hj
        have hj' : j ≤ E.length + 1 := by omega
        have hj'' : j ≤ E.length := by omega
        have ih' := ih hj'
        obtain ⟨v, hmem1, hnot⟩ := hcon' j hj''
        have hlt : ((step)^[j] [start]).length <
            ((step)^[j + 1] [start]).length := by
          by_contra hle
          push Not at hle
          have hsub2 : ∀ v : C, v ∈ (step)^[j] [start] →
              v ∈ (step)^[j + 1] [start] := by
            intro v h
            exact hmono j (j + 1) (Nat.le_succ j) v h
          have hss := hfinset _ _ (hnod j) (hnod (j + 1)) hsub2 hle v hmem1
          exact hnot hss
        omega
    have h1 := hgrowth (E.length + 1) le_rfl
    have h2 := hlen (E.length + 1)
    omega
  rw [hEq]
  constructor
  · intro h
    exact hsound (E.length + 1) v h
  · rintro ⟨k, hp⟩
    obtain ⟨p⟩ := hp
    have hmemR := hcomp start v k p
    by_cases hkle : k ≤ E.length + 1
    · exact hmono k (E.length + 1) hkle v hmemR
    · push Not at hkle
      obtain ⟨i, hi, hstab'⟩ := hstab
      have hstab_all : ∀ j, i ≤ j → ∀ v : C, v ∈ (step)^[j] [start] →
          v ∈ (step)^[i] [start] := by
        intro j hij
        induction j, hij using Nat.le_induction with
        | base =>
          intro v h
          exact h
        | succ j hij ih =>
          intro v h
          rw [Function.iterate_succ_apply'] at h
          have heq : ∀ w : C, w ∈ (step)^[j] [start] ↔ w ∈ (step)^[i] [start] := by
            intro w
            constructor
            · intro hw
              exact ih w hw
            · intro hw
              exact hmono i j hij w hw
          have h' : v ∈ step ((step)^[i] [start]) := (hcongr _ _ heq v).mp h
          have h'' : v ∈ (step)^[i + 1] [start] := by
            rw [Function.iterate_succ_apply']
            exact h'
          exact hstab' v h''
      have hik : i ≤ k := by omega
      have hiE : i ≤ E.length + 1 := by omega
      exact hmono i (E.length + 1) hiE v (hstab_all k hik v hmemR)

/-- sPRM success at raw sample size `N`: graph success on the exact native output. -/
def sprmSuccess {C : Type} [DecidableEq C] (O : Oracles C) (start : C) (goal : Set C)
    (N : ℕ) : Set (ℕ → C) :=
  {ω | GoalReached (sprmVertices O start (rawPrefix N ω)) (sprmEdges O start (rawPrefix N ω))
    start goal}

/-- PRM* success at raw sample size `N`: graph success on the exact native output, whose
radius uses the free-sample count with multiplicity. -/
def prmStarSuccess {C : Type} [DecidableEq C] (O : Oracles C) (radiusOf : ℕ → ℚ)
    (start : C) (goal : Set C) (N : ℕ) : Set (ℕ → C) :=
  {ω | GoalReached (prmStarVertices O start (rawPrefix N ω))
    (prmStarEdges O radiusOf start (rawPrefix N ω)) start goal}

/-- RRT success at raw sample size `N`: graph success on the exact native tree. -/
def rrtSuccess {C : Type} [DecidableEq C] (O : Oracles C) (start : C) (goal : Set C)
    (N : ℕ) : Set (ℕ → C) :=
  {ω | GoalReached (rrt O start (rawPrefix N ω)).1 (rrt O start (rawPrefix N ω)).2 start goal}

/-- RRT* success at raw sample size `N`: graph success on the exact native vertex and edge
lists. -/
def rrtStarSuccess {C : Type} [DecidableEq C] (O : Oracles C) (radiusOf : ℕ → ℚ)
    (start : C) (goal : Set C) (N : ℕ) : Set (ℕ → C) :=
  {ω | GoalReached (rrtStar O radiusOf start (rawPrefix N ω)).1
    (rrtStar O radiusOf start (rawPrefix N ω)).2.1 start goal}

/-- Every RRT vertex is reached from the root, so RRT success is the vertex event. -/
theorem rrtSuccess_eq_vertex_event {C : Type} [DecidableEq C] (O : Oracles C) (start : C)
    (goal : Set C) (N : ℕ) :
    rrtSuccess O start goal N = {ω | ∃ v ∈ (rrt O start (rawPrefix N ω)).1, v ∈ goal} := by
  ext ω
  simp only [rrtSuccess, GoalReached, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hmem, hgoal, -⟩
    exact ⟨v, hmem, hgoal⟩
  · rintro ⟨v, hmem, hgoal⟩
    exact ⟨v, hmem, hgoal, rrt_reachable O start _ v hmem⟩

/-- Every RRT* vertex is reached from the root, so RRT* success is the vertex event. -/
theorem rrtStarSuccess_eq_vertex_event {C : Type} [DecidableEq C] (O : Oracles C)
    (radiusOf : ℕ → ℚ) (start : C) (goal : Set C) (N : ℕ) :
    rrtStarSuccess O radiusOf start goal N =
      {ω | ∃ v ∈ (rrtStar O radiusOf start (rawPrefix N ω)).1, v ∈ goal} := by
  ext ω
  simp only [rrtStarSuccess, GoalReached, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hmem, hgoal, -⟩
    exact ⟨v, hmem, hgoal⟩
  · rintro ⟨v, hmem, hgoal⟩
    have hreach := (rrtStarAux_invar O radiusOf start _ _ _ _
      (rrtStar_init O radiusOf start)).reachable v hmem
    exact ⟨v, hmem, hgoal, hreach⟩

/-- Success events over measurable vertex and edge maps are measurable. -/
private theorem measurableSet_goalReached_preimage {C : Type}
    [MeasurableSpace C] [StandardBorelSpace C] {V : (ℕ → C) → List C}
    {E : (ℕ → C) → List (C × C)} (hV : Measurable V) (hE : Measurable E)
    (start : C) {goal : Set C} (hgoal : MeasurableSet goal) :
    MeasurableSet {ω | GoalReached (V ω) (E ω) start goal} := by
  classical
  have hReach : Measurable (fun E : List (C × C) => reachableFrom E start) := by
    apply measurable_list_of_ofFn
    intro n
    let T : List (C × C) → List C → List C :=
      fun E R => (R ++ ((E.filter fun e => decide (e.1 ∈ R)).map Prod.snd)).dedup
    let S : List (C × C) × List C → List (C × C) × List C :=
      fun p => (p.1, T p.1 p.2)
    have hS : Measurable S := by
      change Measurable (fun p : List (C × C) × List C =>
        (p.1, ((p.2 ++ ((p.1.filter fun e => decide (e.1 ∈ p.2)).map Prod.snd)).dedup)))
      have hq : Measurable (fun r : List C × (C × C) => decide (r.2.1 ∈ r.1)) :=
        measurable_list_mem.comp
          ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
      have hF := measurable_list_filter (δ := List C) (α := C × C) hq
      have hswap : Measurable
          (Prod.swap : List (C × C) × List C → List C × List (C × C)) :=
        measurable_swap
      have ht1 : Measurable (fun p : List (C × C) × List C =>
          (p.1.filter fun e => decide (e.1 ∈ p.2))) :=
        hF.comp hswap
      have hf : Measurable (Prod.snd ∘ Prod.snd : Unit × (C × C) → C) :=
        measurable_snd.comp measurable_snd
      have hmap := measurable_list_map (δ := Unit) (α := C × C) (β := C) hf
      have hpair : Measurable (fun p : List (C × C) × List C =>
          ((), (p.1.filter fun e => decide (e.1 ∈ p.2)))) :=
        measurable_const.prodMk ht1
      have ht2 : Measurable (fun p : List (C × C) × List C =>
          ((p.1.filter fun e => decide (e.1 ∈ p.2)).map Prod.snd)) :=
        hmap.comp hpair
      have ht3 : Measurable (fun p : List (C × C) × List C =>
          p.2 ++ ((p.1.filter fun e => decide (e.1 ∈ p.2)).map Prod.snd)) :=
        measurable_list_append.comp (measurable_snd.prodMk ht2)
      refine Measurable.prodMk measurable_fst ?_
      exact measurable_list_dedup.comp ht3
    have hSn : Measurable (S^[n + 1]) := hS.iterate (n + 1)
    have hbase : Measurable
        (fun v : Fin n → C × C => (List.ofFn v, [start])) :=
      (measurable_list_ofFn n).prodMk measurable_const
    have hcompM : Measurable
        (fun v : Fin n → C × C => (S^[n + 1] (List.ofFn v, [start])).2) :=
      measurable_snd.comp (hSn.comp hbase)
    have hiter : ∀ k : ℕ, ∀ E : List (C × C), ∀ R : List C,
        S^[k] (E, R) = (E, (T E)^[k] R) := by
      intro k
      induction k with
      | zero =>
        intro E R
        exact rfl
      | succ k ih =>
        intro E R
        rw [Function.iterate_succ_apply', ih]
        change (E, T E ((T E)^[k] R)) = (E, (T E)^[k + 1] R)
        rw [Function.iterate_succ_apply']
    have heqI : ∀ v : Fin n → C × C, (S^[n + 1] (List.ofFn v, [start])).2 =
        reachableFrom (List.ofFn v) start := by
      intro v
      have hlen : (List.ofFn v).length = n := List.length_ofFn
      have hreach : reachableFrom (List.ofFn v) start =
          (T (List.ofFn v))^[((List.ofFn v).length) + 1] [start] := rfl
      rw [hiter]
      change (T (List.ofFn v))^[n + 1] [start] = reachableFrom (List.ofFn v) start
      rw [hreach, hlen]
    have hfinal : Measurable
        (fun v : Fin n → C × C => reachableFrom (List.ofFn v) start) := by
      simpa only [heqI] using hcompM
    exact hfinal
  have hFilt : Measurable (fun ω => (V ω).filter
      (fun v => decide (v ∈ reachableFrom (E ω) start))) := by
    have hq : Measurable
        (fun p : List (C × C) × C => decide (p.2 ∈ reachableFrom p.1 start)) := by
      have hmem : Measurable (fun r : C × List C => decide (r.1 ∈ r.2)) :=
        measurable_list_mem
      have hpair : Measurable
          (fun p : List (C × C) × C => (p.2, reachableFrom p.1 start)) :=
        measurable_snd.prodMk (hReach.comp measurable_fst)
      exact hmem.comp hpair
    have hG : Measurable (fun p : List (C × C) × List C =>
        p.2.filter (fun v => decide (v ∈ reachableFrom p.1 start))) :=
      measurable_list_filter hq
    have hpair2 : Measurable (fun ω => (E ω, V ω)) := hE.prodMk hV
    exact hG.comp hpair2
  have heq : {ω | GoalReached (V ω) (E ω) start goal} =
      (fun ω => (V ω).filter
        (fun v => decide (v ∈ reachableFrom (E ω) start))) ⁻¹'
        {l : List C | ∃ a ∈ l, a ∈ goal} := by
    ext ω
    simp only [GoalReached, Set.mem_ofPred_eq, Set.mem_preimage, List.mem_filter]
    constructor
    · rintro ⟨v, hmemV, hgoal, k, hp⟩
      refine ⟨v, ⟨hmemV, ?_⟩, hgoal⟩
      have hr : v ∈ reachableFrom (E ω) start :=
        (mem_reachableFrom_iff (E ω) start v).mpr ⟨k, hp⟩
      exact decide_eq_true_eq.mpr hr
    · rintro ⟨v, ⟨hmemV, hdec⟩, hgoal⟩
      have hr : v ∈ reachableFrom (E ω) start := of_decide_eq_true hdec
      obtain ⟨k, hp⟩ := (mem_reachableFrom_iff (E ω) start v).mp hr
      exact ⟨v, hmemV, hgoal, k, hp⟩
  rw [heq]
  exact (measurableSet_list_exists_mem hgoal).preimage hFilt

/-- In a standard Borel configuration space, with measurable oracles
and a measurable goal, the sPRM success event is measurable. -/
theorem measurableSet_sprmSuccess {C : Type} [DecidableEq C] [MeasurableSpace C]
    [StandardBorelSpace C] {O : Oracles C} (hO : OraclesMeasurable O) (start : C)
    {goal : Set C} (hgoal : MeasurableSet goal) (N : ℕ) :
    MeasurableSet (sprmSuccess O start goal N) := by
  have hV : Measurable (fun ω : ℕ → C => sprmVertices O start (rawPrefix N ω)) :=
    (measurable_sprmVertices hO start).comp (measurable_rawPrefix N)
  have hE : Measurable (fun ω : ℕ → C => sprmEdges O start (rawPrefix N ω)) :=
    (measurable_sprmEdges hO start).comp (measurable_rawPrefix N)
  exact measurableSet_goalReached_preimage hV hE start hgoal

/-- In a standard Borel configuration space, with measurable oracles
and a measurable goal, the PRM* success event is measurable, with its
count-dependent radius. -/
theorem measurableSet_prmStarSuccess {C : Type} [DecidableEq C] [MeasurableSpace C]
    [StandardBorelSpace C] {O : Oracles C} (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ)
    (start : C) {goal : Set C} (hgoal : MeasurableSet goal) (N : ℕ) :
    MeasurableSet (prmStarSuccess O radiusOf start goal N) := by
  have hV : Measurable (fun ω : ℕ → C => prmStarVertices O start (rawPrefix N ω)) :=
    (measurable_prmStarVertices hO start).comp (measurable_rawPrefix N)
  have hE : Measurable
      (fun ω : ℕ → C => prmStarEdges O radiusOf start (rawPrefix N ω)) :=
    (measurable_prmStarEdges hO radiusOf start).comp (measurable_rawPrefix N)
  exact measurableSet_goalReached_preimage hV hE start hgoal

/-- In a standard Borel configuration space, with measurable oracles
and a measurable goal, the RRT success event is measurable. -/
theorem measurableSet_rrtSuccess {C : Type} [DecidableEq C] [MeasurableSpace C]
    [StandardBorelSpace C] {O : Oracles C} (hO : OraclesMeasurable O) (start : C)
    {goal : Set C} (hgoal : MeasurableSet goal) (N : ℕ) :
    MeasurableSet (rrtSuccess O start goal N) := by
  rw [rrtSuccess_eq_vertex_event]
  exact measurableSet_rrt_vertex_event hO start N hgoal

/-- In a standard Borel configuration space, with measurable oracles
and a measurable goal, the RRT* success event is measurable. -/
theorem measurableSet_rrtStarSuccess {C : Type} [DecidableEq C] [MeasurableSpace C]
    [StandardBorelSpace C] {O : Oracles C} (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ)
    (start : C) {goal : Set C} (hgoal : MeasurableSet goal) (N : ℕ) :
    MeasurableSet (rrtStarSuccess O radiusOf start goal N) := by
  rw [rrtStarSuccess_eq_vertex_event]
  exact measurableSet_rrtStar_vertex_event hO radiusOf start N hgoal

/-! ## Limit clauses and the raw clock -/

/-- For a sequence bounded by `1`, convergence to `1` is KF Definition 14's liminf
clause. -/
theorem tendsto_one_iff_liminf_eq_one {u : ℕ → ℝ≥0∞} (hu : ∀ n, u n ≤ 1) :
    Tendsto u atTop (𝓝 1) ↔ liminf u atTop = 1 := by
  constructor
  · intro h
    exact h.liminf_eq
  · intro h
    have hsup : limsup u atTop ≤ 1 :=
      limsup_le_of_le isCobounded_le_of_bot (Eventually.of_forall hu)
    exact tendsto_of_le_liminf_of_limsup_le (le_of_eq h.symm) hsup isBounded_le_of_top
      isBounded_ge_of_bot

/-- Limit-clause transport: under a probability measure, events containing success events
whose probabilities tend to `1` also have probabilities tending to `1`. This transports
only the limit clause. -/
theorem tendsto_found_of_success_subset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S F : ℕ → Set Ω} (hsub : ∀ N, S N ⊆ F N)
    (hS : Tendsto (fun N => μ (S N)) atTop (𝓝 1)) :
    Tendsto (fun N => μ (F N)) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hS tendsto_const_nhds
    (Eventually.of_forall fun N => measure_mono (hsub N))
    (Eventually.of_forall fun N => prob_le_one)

/-- When the (measurable) collision test accepts a set of full sample
mass under the probability law `ν`, almost surely no raw prefix loses
a sample to the filter, simultaneously for every `N`. This is a
no-rejection identity, not a time change between raw and accepted samples. -/
theorem ae_rawPrefix_filter_eq {C : Type} [MeasurableSpace C] (O : Oracles C)
    (hfree : Measurable O.free) (ν : Measure C) [IsProbabilityMeasure ν]
    (hν : ν {x | O.free x = true} = 1) :
    ∀ᵐ ω ∂(streamLaw ν), ∀ N, (rawPrefix N ω).filter O.free = rawPrefix N ω := by
  have hmem : ∀ᵐ x ∂ν, O.free x = true := by
    have hset : MeasurableSet {x | O.free x = true} :=
      measurableSet_eq_fun hfree measurable_const
    have h0 := (prob_compl_eq_zero_iff hset).mpr hν
    rw [Set.compl_ofPred] at h0
    exact ae_iff.mpr h0
  have hcoord : ∀ i, ∀ᵐ ω ∂(streamLaw ν), O.free (ω i) = true := by
    intro i
    have hme : AEMeasurable (fun ω : ℕ → C => ω i) (streamLaw ν) :=
      (measurable_pi_apply i).aemeasurable
    have hset : MeasurableSet {x | O.free x = true} :=
      measurableSet_eq_fun hfree measurable_const
    have h2 : ∀ᵐ y ∂((streamLaw ν).map fun ω => ω i), O.free y = true := by
      rw [streamLaw_map_eval]
      exact hmem
    exact (ae_map_iff hme hset).mp h2
  have hall : ∀ᵐ ω ∂(streamLaw ν), ∀ i, O.free (ω i) = true := ae_all_iff.mpr hcoord
  refine hall.mono fun ω hω N => ?_
  rw [List.filter_eq_self]
  intro a ha
  simp only [rawPrefix] at ha
  rw [List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  exact hω _

/-! ## Euclidean box carrier -/

namespace SourceBox

/-- The box law transported to `EuclideanSpace ℝ (Fin d)` by `WithLp.toLp 2`. The map
preserves volume; it does not carry sup-metric balls to Euclidean balls. -/
noncomputable def euclidLaw {d : ℕ} (B : SourceBox d) : Measure (EuclideanSpace ℝ (Fin d)) :=
  B.law.map (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))

/-- The Euclidean box law is a probability measure. -/
instance isProbabilityMeasure_euclidLaw {d : ℕ} (B : SourceBox d) :
    IsProbabilityMeasure B.euclidLaw := by
  unfold euclidLaw
  infer_instance

/-- The box in `EuclideanSpace ℝ (Fin d)`: the preimage of the box under `WithLp.ofLp`. -/
def euclidCarrier {d : ℕ} (B : SourceBox d) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' B.carrier

/-- The Euclidean box is the image of the box under `WithLp.toLp 2`. -/
theorem euclidCarrier_eq_image {d : ℕ} (B : SourceBox d) :
    B.euclidCarrier = (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) '' B.carrier := by
  ext x
  simp only [euclidCarrier, Set.mem_preimage, Set.mem_image]
  constructor
  · intro hx
    exact ⟨WithLp.ofLp x, hx, WithLp.toLp_ofLp 2 x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa only [WithLp.ofLp_toLp] using hy

/-- The Euclidean box is measurable. -/
theorem measurableSet_euclidCarrier {d : ℕ} (B : SourceBox d) :
    MeasurableSet B.euclidCarrier := by
  have hmeas : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
    (PiLp.continuous_ofLp 2 _).measurable
  exact hmeas B.measurableSet_carrier

/-- The Euclidean box law is Lebesgue measure restricted to the Euclidean box and
normalized. -/
theorem euclidLaw_eq_cond {d : ℕ} (B : SourceBox d) :
    B.euclidLaw = ProbabilityTheory.cond volume B.euclidCarrier := by
  have hmeas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' B.euclidCarrier =
      B.carrier := by
    ext x
    simp only [Set.mem_preimage, euclidCarrier]
  have hden : volume B.carrier = volume B.euclidCarrier :=
    ((PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      B.measurableSet_carrier.nullMeasurableSet).symm
  apply MeasureTheory.Measure.ext
  intro s hs
  have hnum : volume (B.carrier ∩ (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' s) =
      volume (B.euclidCarrier ∩ s) := by
    have h : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' (B.euclidCarrier ∩ s) =
        B.carrier ∩ (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹' s := by
      rw [Set.preimage_inter, hpre]
    have hmp := (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      ((measurableSet_euclidCarrier B).inter hs).nullMeasurableSet
    rw [h] at hmp
    exact hmp
  simp only [euclidLaw, law]
  rw [MeasureTheory.Measure.map_apply hmeas hs,
    ProbabilityTheory.cond_apply B.measurableSet_carrier _ _,
    ProbabilityTheory.cond_apply (measurableSet_euclidCarrier B) _ s, hnum, hden]

/-- The Euclidean box law is supported on the Euclidean box. -/
theorem euclidLaw_compl_euclidCarrier {d : ℕ} (B : SourceBox d) :
    B.euclidLaw B.euclidCarrierᶜ = 0 := by
  rw [euclidLaw_eq_cond, ProbabilityTheory.cond_apply (measurableSet_euclidCarrier B),
    Set.inter_compl_self, measure_empty, mul_zero]

/-- Under the stream law of the Euclidean box law, every raw sample is uniform on the
Euclidean box. -/
theorem isUniform_euclidSample {d : ℕ} (B : SourceBox d) (i : ℕ) :
    MeasureTheory.pdf.IsUniform (fun ω : ℕ → EuclideanSpace ℝ (Fin d) => ω i) B.euclidCarrier
      (streamLaw B.euclidLaw) volume := by
  refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
  rw [streamLaw_map_eval]
  exact euclidLaw_eq_cond B

/-- The source domain of KF Section 2 on a box: the free set is the closure of an open
subset of the box, and the goal is open relative to the free set. Ambient openness of the
goal is a sufficient special case. -/
structure IsKFProblem {d : ℕ} (B : SourceBox d) (P : RegionProblem (EuclideanSpace ℝ (Fin d))) :
    Prop where
  /-- The free set is the closure of an open subset of the box. -/
  exists_isOpen : ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ U ⊆ B.euclidCarrier ∧
    P.free = closure U
  /-- The goal is open relative to the free set. -/
  goalRelOpen : P.IsGoalRelOpen

/-- The free set of a source problem has positive volume. -/
private theorem volume_free_pos {d : ℕ} (B : SourceBox d)
    {P : RegionProblem (EuclideanSpace ℝ (Fin d))} (hP : B.IsKFProblem P) :
    0 < volume P.free := by
  obtain ⟨U, hUopen, _, hfree⟩ := hP.exists_isOpen
  have hUmem : P.init ∈ closure U := by
    rw [← hfree]
    exact P.init_mem
  have hne : U.Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr ?_
    rintro rfl
    rw [closure_empty] at hUmem
    exact Set.notMem_empty _ hUmem
  have hsub : U ⊆ P.free := by
    rw [hfree]
    exact subset_closure
  exact lt_of_lt_of_le (hUopen.measure_pos volume hne) (measure_mono hsub)

/-- The free set of a source problem has finite volume. -/
private theorem volume_free_ne_top {d : ℕ} (B : SourceBox d)
    {P : RegionProblem (EuclideanSpace ℝ (Fin d))} (hP : B.IsKFProblem P) :
    volume P.free ≠ ⊤ := by
  obtain ⟨U, _, hUsub, hfree⟩ := hP.exists_isOpen
  have hKcompact : IsCompact (Set.univ.pi fun i => Set.Icc (B.lo i) (B.hi i)) :=
    isCompact_univ_pi fun i => isCompact_Icc
  have hKclosed : IsClosed (Set.univ.pi fun i => Set.Icc (B.lo i) (B.hi i)) :=
    hKcompact.isClosed
  have hcarrier : B.carrier ⊆ Set.univ.pi fun i => Set.Icc (B.lo i) (B.hi i) := by
    intro x hx i _
    exact Set.Ioo_subset_Icc_self (hx i (Set.mem_univ i))
  have hclosed : IsClosed (@WithLp.ofLp 2 (Fin d → ℝ) ⁻¹'
      (Set.univ.pi fun i => Set.Icc (B.lo i) (B.hi i))) :=
    hKclosed.preimage (PiLp.continuous_ofLp 2 _)
  have hsub : closure U ⊆ @WithLp.ofLp 2 (Fin d → ℝ) ⁻¹'
      (Set.univ.pi fun i => Set.Icc (B.lo i) (B.hi i)) :=
    closure_minimal (fun x hx => hcarrier (hUsub hx)) hclosed
  have hmp : volume (@WithLp.ofLp 2 (Fin d → ℝ) ⁻¹'
      (Set.univ.pi fun i => Set.Icc (B.lo i) (B.hi i))) =
      volume (Set.univ.pi fun i => Set.Icc (B.lo i) (B.hi i)) :=
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      hKclosed.measurableSet.nullMeasurableSet
  have hfin : volume (@WithLp.ofLp 2 (Fin d → ℝ) ⁻¹'
      (Set.univ.pi fun i => Set.Icc (B.lo i) (B.hi i))) < ⊤ := by
    rw [hmp]
    exact hKcompact.measure_lt_top
  have hle : volume P.free ≤ volume (@WithLp.ofLp 2 (Fin d → ℝ) ⁻¹'
      (Set.univ.pi fun i => Set.Icc (B.lo i) (B.hi i))) := by
    rw [hfree]
    exact measure_mono hsub
  exact ne_of_lt (lt_of_le_of_lt hle hfin)

/-- The free-set law of a source problem is a probability measure: the free set has
positive finite volume. -/
theorem isProbabilityMeasure_freeLaw {d : ℕ} (B : SourceBox d)
    {P : RegionProblem (EuclideanSpace ℝ (Fin d))} (hP : B.IsKFProblem P) :
    IsProbabilityMeasure P.freeLaw := by
  unfold RegionProblem.freeLaw
  exact ProbabilityTheory.cond_isProbabilityMeasure_of_finite (ne_of_gt (volume_free_pos B hP))
    (volume_free_ne_top B hP)

/-- A robustly feasible source problem has a goal of positive mass under the free-set law,
by the goal ball and the support of the law. -/
theorem IsKFProblem.freeLaw_goal_pos {d : ℕ} {B : SourceBox d}
    {P : RegionProblem (EuclideanSpace ℝ (Fin d))} (hP : B.IsKFProblem P)
    (h : P.RobustlyFeasible) : 0 < P.freeLaw P.goal := by
  obtain ⟨U, _, _, hfree⟩ := hP.exists_isOpen
  obtain ⟨g, r, hr, hball⟩ := h.exists_ball_subset_goal hP.goalRelOpen
  have hfree_meas : MeasurableSet P.free := by
    rw [hfree]
    exact isClosed_closure.measurableSet
  have hgoal : 0 < volume P.goal :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume g hr) (measure_mono hball)
  have hinter : P.free ∩ P.goal = P.goal :=
    Set.inter_eq_self_of_subset_right P.goal_subset
  unfold RegionProblem.freeLaw
  rw [ProbabilityTheory.cond_apply hfree_meas, hinter]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (volume_free_ne_top B hP)) ?_
  exact ne_of_gt hgoal

/-- A robustly feasible source problem has a goal of positive mass under the Euclidean box
law, by the goal ball and the support of the law. -/
theorem IsKFProblem.euclidLaw_goal_pos {d : ℕ} {B : SourceBox d}
    {P : RegionProblem (EuclideanSpace ℝ (Fin d))} (hP : B.IsKFProblem P)
    (h : P.RobustlyFeasible) : 0 < B.euclidLaw P.goal := by
  obtain ⟨U, hUopen, hUsub, hfree⟩ := hP.exists_isOpen
  obtain ⟨g, r, hr, hball⟩ := h.exists_ball_subset_goal hP.goalRelOpen
  have hg : g ∈ closure U := by
    have hmem : g ∈ P.free := P.goal_subset (hball (Metric.mem_ball_self hr))
    rw [← hfree]
    exact hmem
  have hne : (Metric.ball g r ∩ U).Nonempty := by
    rw [Metric.mem_closure_iff] at hg
    obtain ⟨y, hyU, hyd⟩ := hg r hr
    have hyd' : dist y g < r := by
      rw [dist_comm]
      exact hyd
    exact ⟨y, Metric.mem_ball.mpr hyd', hyU⟩
  have hopen : IsOpen (Metric.ball g r ∩ U) := Metric.isOpen_ball.inter hUopen
  have hpos : 0 < volume (Metric.ball g r ∩ U) := hopen.measure_pos volume hne
  have hsub : Metric.ball g r ∩ U ⊆ P.goal ∩ B.euclidCarrier :=
    Set.inter_subset_inter hball hUsub
  have hfin : volume B.euclidCarrier ≠ ⊤ := by
    have hmp : volume (@WithLp.ofLp 2 (Fin d → ℝ) ⁻¹' B.carrier) = volume B.carrier :=
      (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
        B.measurableSet_carrier.nullMeasurableSet
    have hlt : volume (@WithLp.ofLp 2 (Fin d → ℝ) ⁻¹' B.carrier) < ⊤ := by
      rw [hmp]
      exact B.volume_carrier_lt_top
    exact ne_of_lt hlt
  rw [euclidLaw_eq_cond, ProbabilityTheory.cond_apply (measurableSet_euclidCarrier B),
    Set.inter_comm B.euclidCarrier P.goal]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hfin) ?_
  refine ne_of_gt (lt_of_lt_of_le hpos ?_)
  exact measure_mono hsub

end SourceBox

/-! ## Native outputs and the Definition-14 limit clause -/

/-- The native sPRM graph of a problem, for problem-dependent oracles, rooted at the
initial configuration. -/
def sprmOutput {E : Type} [TopologicalSpace E] [DecidableEq E] (O : RegionProblem E → Oracles E)
    (P : RegionProblem E) (samples : List E) : PlannerGraph E :=
  (sprmVertices (O P) P.init samples, sprmEdges (O P) P.init samples)

/-- The native PRM* graph of a problem, for problem-dependent oracles, rooted at the
initial configuration. -/
def prmStarOutput {E : Type} [TopologicalSpace E] [DecidableEq E]
    (O : RegionProblem E → Oracles E) (radiusOf : ℕ → ℚ) (P : RegionProblem E)
    (samples : List E) : PlannerGraph E :=
  (prmStarVertices (O P) P.init samples, prmStarEdges (O P) radiusOf P.init samples)

/-- The native RRT tree of a problem, for problem-dependent oracles, rooted at the initial
configuration. -/
def rrtOutput {E : Type} [TopologicalSpace E] [DecidableEq E] (O : RegionProblem E → Oracles E)
    (P : RegionProblem E) (samples : List E) : PlannerGraph E :=
  rrt (O P) P.init samples

/-- The native RRT* vertex and edge lists of a problem, for problem-dependent oracles,
rooted at the initial configuration. -/
def rrtStarOutput {E : Type} [TopologicalSpace E] [DecidableEq E]
    (O : RegionProblem E → Oracles E) (radiusOf : ℕ → ℚ) (P : RegionProblem E)
    (samples : List E) : PlannerGraph E :=
  ((rrtStar (O P) radiusOf P.init samples).1, (rrtStar (O P) radiusOf P.init samples).2.1)

/-- The stream law assigns probability at most `1` to any event. -/
private theorem streamLaw_apply_le_one {C : Type*} [MeasurableSpace C] {ν : Measure C}
    (hν : IsProbabilityMeasure ν) (s : Set (ℕ → C)) :
    @streamLaw _ _ ν hν s ≤ 1 := by
  have hS := @isProbabilityMeasure_streamLaw _ _ ν hν
  have hZ := @instIsZeroOrProbabilityMeasureOfIsProbabilityMeasure _ _ _ hS
  exact @prob_le_one _ _ _ hZ _

/-- KF Definition 14's liminf clause is convergence of the success
probabilities to `1`. For unrestricted `output` the two sides compare
outer measures of the success events unless those events are
measurable. -/
theorem kf_graph_success_liminf_eq_one_iff_tendsto {d : ℕ} (B : SourceBox d)
    (output : RegionProblem (EuclideanSpace ℝ (Fin d)) → List (EuclideanSpace ℝ (Fin d)) →
      PlannerGraph (EuclideanSpace ℝ (Fin d))) :
    (∀ (P : RegionProblem (EuclideanSpace ℝ (Fin d))) (hP : B.IsKFProblem P),
        P.RobustlyFeasible →
        liminf (fun N => (@streamLaw _ _ P.freeLaw (B.isProbabilityMeasure_freeLaw hP))
          {ω | GoalReached (output P (rawPrefix N ω)).1 (output P (rawPrefix N ω)).2 P.init
            P.goal}) atTop = 1) ↔
      ∀ (P : RegionProblem (EuclideanSpace ℝ (Fin d))) (hP : B.IsKFProblem P),
        P.RobustlyFeasible →
        Tendsto (fun N => (@streamLaw _ _ P.freeLaw (B.isProbabilityMeasure_freeLaw hP))
          {ω | GoalReached (output P (rawPrefix N ω)).1 (output P (rawPrefix N ω)).2 P.init
            P.goal}) atTop (𝓝 1) := by
  constructor
  · intro h P hP hR
    refine (tendsto_one_iff_liminf_eq_one ?_).mpr (h P hP hR)
    exact fun N => streamLaw_apply_le_one (B.isProbabilityMeasure_freeLaw hP) _
  · intro h P hP hR
    refine (tendsto_one_iff_liminf_eq_one ?_).mp (h P hP hR)
    exact fun N => streamLaw_apply_le_one (B.isProbabilityMeasure_freeLaw hP) _

end Cslib.Planning.MotionPlanning.SamplingPlanners
