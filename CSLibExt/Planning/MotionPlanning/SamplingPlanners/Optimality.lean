/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.SamplingPlanners.RobustFeasibility
public import CSLibExt.Planning.MotionPlanning.PathShortening
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Robust optimality and graph costs for sampling-based planners

Interface definitions for the asymptotic optimality notions of Karaman and Frazzoli,
*Sampling-based Algorithms for Optimal Motion Planning*, IJRR 2011 (cited as KF, by
page of the 2011 author manuscript), and Solovey, Janson, Schmerling, Frazzoli and
Pavone, *Revisiting the Asymptotic Optimality of RRT\**, ICRA 2020
(arXiv:1909.09688v2).

* Weak clearance (`WeakClearance`) uses a selected reading of KF p. 21: an
  endpoint-fixed `Path.Homotopy` to a strongly clear path whose slices are all of
  finite variation and collision free, with positive strong clearance at every
  positive parameter, and which converges in the BV distance `bvDist` to the original
  path at parameter zero (root-BV convergence). Endpoint fixing and the BV topology
  are reading choices, supported by KF's BV limit on p. 22 and its use on p. 55; they
  are not printed clauses and do not follow from an ordinary homotopy.
* Costs: `KFCost` is KF's cost class (p. 6): zero exactly on constant admissible
  collision-free paths, and on all admissible paths prefix monotonicity under
  KF's concatenation (Mathlib's `Path.trans`) and a total-variation bound.
  Length is an instance (`KFCost.length`). No additivity, cycle removal,
  reparameterization invariance or measurability is assumed.
* Graph costs: `graphBestCost` is the infimum of a cost over the forward geometric
  realizations (`PPath.realize`) of the native directed walks from the start to a
  vertex in a terminal set. The goal view and the closure-of-goal view are distinct;
  only `Y_closure ≤ Y_goal` holds in general. `GraphSourceAgreement` is the named
  interface for exact source-minimum claims: inclusion of realized walks, cost
  domination, and, on graph success, attainment of the source infimum by a realized walk.
* The four native length processes (`sprmBestCost`, `prmStarBestCost`, `rrtBestCost`,
  `rrtStarBestCost`) come from the one generic functional and, in the Borel
  second-countable standard-Borel setting with measurable oracles, are measurable for
  every measurable terminal set; the closure-view corollaries need no measurability of
  the goal itself.
* Asymptotic optimality: `AlmostSurelyOptimal` is the almost-everywhere limsup form
  (failure set outer-null) with a probability law and a finite optimum;
  `KFAsymptoticallyOptimal` binds it to source problems, the full KF cost class and the
  actual graph; `SoloveyOptimalInProb` is the fixed-`ε` event-limit form of Solovey et
  al.'s Theorem 1.

No planner optimality theorem is proved here.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Cslib.Planning.MotionPlanning

/-! ## Polygonal length -/

/-- The extended length of a finite polyline: the sum of consecutive extended distances. -/
noncomputable def polyLength {C : Type*} [PseudoEMetricSpace C] : List C → ℝ≥0∞
  | [] => 0
  | [_] => 0
  | a :: b :: rest => edist a b + polyLength (b :: rest)

/-- On the plane, the extended polyline length agrees with `PathShortening.polyLen`. -/
theorem polyLength_eq_ofReal_polyLen (l : List plane) :
    polyLength l = ENNReal.ofReal (PathShortening.polyLen l) := by
  have hnonneg : ∀ m : List plane, 0 ≤ PathShortening.polyLen m := by
    intro m
    induction m with
    | nil => rw [PathShortening.polyLen_nil]
    | cons a m ih =>
      cases m with
      | nil => rw [PathShortening.polyLen_singleton]
      | cons b rest =>
        rw [PathShortening.polyLen_cons_cons]
        exact add_nonneg dist_nonneg ih
  induction l with
  | nil => simp only [polyLength, PathShortening.polyLen_nil, ENNReal.ofReal_zero]
  | cons a l ih =>
    cases l with
    | nil => simp only [polyLength, PathShortening.polyLen_singleton, ENNReal.ofReal_zero]
    | cons b rest =>
      simp only [polyLength, PathShortening.polyLen_cons_cons]
      rw [ENNReal.ofReal_add dist_nonneg (hnonneg _), edist_dist, ih]

/-! ## BV distance and weak clearance -/

/-- The BV distance of KF p. 22: the `L¹` norm on `[0, 1]` plus the total variation of the
pointwise difference of the two paths, as an extended value. It is not a topology on all
paths and does not assert finite variation. -/
noncomputable def bvDist {E : Type*} [NormedAddCommGroup E] {x y x' y' : E}
    (σ₁ : Path x y) (σ₂ : Path x' y') : ℝ≥0∞ :=
  (∫⁻ t in Set.Icc (0 : ℝ) 1, ‖σ₁.extend t - σ₂.extend t‖ₑ) +
    eVariationOn (fun t => σ₁.extend t - σ₂.extend t) (Set.Icc 0 1)

/-- Weak `δ`-clearance, in the selected root-BV, endpoint-fixed reading of KF p. 21:
an endpoint-fixed homotopy `H` from `σ` to a path `σ'` with strong `δ`-clearance, every
slice of finite variation and in `F` (including the slice at `0`), every positive slice
with some positive strong clearance, and the slices converging to `σ` in `bvDist` at
parameter `0`. Source use has `δ > 0`. -/
def WeakClearance {E : Type*} [NormedAddCommGroup E] (F : Set E) (δ : ℝ) {x y : E}
    (σ : Path x y) : Prop :=
  ∃ (σ' : Path x y) (H : Path.Homotopy σ σ'), StrongClearance F δ σ' ∧
    (∀ α : unitInterval, IsBVPath (H.eval α) ∧ ∀ t, H.eval α t ∈ F) ∧
    (∀ α : unitInterval, 0 < (α : ℝ) → ∃ δα > 0, StrongClearance F δα (H.eval α)) ∧
    Tendsto (fun α : unitInterval => bvDist (H.eval α) σ) (𝓝 0) (𝓝 0)

/-- A finite-variation path with strong `δ`-clearance, `δ > 0`, has weak `δ`-clearance,
through the constant homotopy. -/
theorem StrongClearance.weakClearance {E : Type*} [NormedAddCommGroup E] {F : Set E} {δ : ℝ}
    (hδ : 0 < δ) {x y : E} {σ : Path x y} (hbv : IsBVPath σ) (h : StrongClearance F δ σ) :
    WeakClearance F δ σ := by
  have heval : ∀ α : unitInterval, (Path.Homotopy.refl σ).eval α = σ := by
    intro α
    ext t
    simp [Path.Homotopy.eval]
  have hbvDist : bvDist σ σ = 0 := by
    unfold bvDist
    simp only [sub_self, eNorm_zero, lintegral_zero, zero_add]
    rw [eVariationOn.eq_zero_iff]
    exact fun x _ y _ => edist_self _
  refine ⟨σ, Path.Homotopy.refl σ, h, ?_, ?_, ?_⟩
  · intro α
    rw [heval α]
    exact ⟨hbv, fun t => (h t).1⟩
  · intro α _
    exact ⟨δ, hδ, by rw [heval α]; exact h⟩
  · have hfun (α : unitInterval) : bvDist ((Path.Homotopy.refl σ).eval α) σ = 0 := by
      rw [heval α, hbvDist]
    simp only [hfun]
    exact tendsto_const_nhds

/-- A path with weak clearance is the BV limit of finite-variation paths with the same
endpoints and positive strong clearance. -/
theorem WeakClearance.exists_tendsto_bvDist {E : Type*} [NormedAddCommGroup E] {F : Set E}
    {δ : ℝ} {x y : E} {σ : Path x y} (h : WeakClearance F δ σ) :
    ∃ σs : ℕ → Path x y, (∀ n, IsBVPath (σs n) ∧ ∃ δn > 0, StrongClearance F δn (σs n)) ∧
      Tendsto (fun n => bvDist (σs n) σ) atTop (𝓝 0) := by
  obtain ⟨_, H, _, hBV, hPos, hTend⟩ := h
  have hmem : ∀ n : ℕ, (1 / ((n : ℝ) + 2) : ℝ) ∈ unitInterval := by
    intro n
    apply unitInterval.div_mem zero_le_one _ _
    · positivity
    · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  have hpos : ∀ n : ℕ, 0 < (1 / ((n : ℝ) + 2) : ℝ) := by
    intro n
    positivity
  let α : ℕ → unitInterval := fun n => ⟨1 / ((n : ℝ) + 2), hmem n⟩
  have hα0 : Tendsto (fun n : ℕ => ((α n : unitInterval) : ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => 1 / (((n + 2 : ℕ) : ℝ))) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 2).2 tendsto_one_div_atTop_nhds_zero_nat
    have heq : (fun n : ℕ => ((α n : unitInterval) : ℝ)) =
        fun n : ℕ => 1 / (((n + 2 : ℕ) : ℝ)) := by
      funext n
      simp only [α]
      congr 1
      push_cast
      ring
    rw [heq]
    exact hlim
  have hα : Tendsto α atTop (𝓝 0) := tendsto_subtype_rng.mpr hα0
  refine ⟨fun n => H.eval (α n), ?_, hTend.comp hα⟩
  intro n
  refine ⟨(hBV (α n)).1, ?_⟩
  exact hPos (α n) (hpos n)

/-! ## The KF cost class -/

/-- KF's cost class (p. 6): finite nonnegative values, zero exactly on constant admissible
paths in `F`, and, on all admissible paths, monotone under KF's concatenation (Mathlib's
`Path.trans`) and bounded by a constant times total variation. No additivity,
measurability or reparameterization invariance is assumed. Here `cost` is a total
extension of a source cost: it is defined on every path, the three laws constrain it
only on admissible (bounded variation) paths, and two extensions of one source cost can
disagree off that domain. -/
structure KFCost {E : Type*} [MetricSpace E] (F : Set E) where
  /-- The cost of a path. -/
  cost : ∀ {x y : E}, Path x y → ℝ≥0
  /-- An admissible collision-free path has zero cost exactly when it is constant. -/
  cost_eq_zero_iff : ∀ {x y : E} (σ : Path x y), IsBVPath σ → (∀ t, σ t ∈ F) →
    (cost σ = 0 ↔ ∀ t, σ t = x)
  /-- Prefix monotonicity under KF's concatenation, on all admissible paths. -/
  cost_le_cost_trans : ∀ {x y z : E} (σ₁ : Path x y) (σ₂ : Path y z), IsBVPath σ₁ →
    IsBVPath σ₂ → cost σ₁ ≤ cost (σ₁.trans σ₂)
  /-- The cost is bounded by a constant times the total variation, on all admissible paths. -/
  exists_le_mul_pathLength : ∃ k : ℝ≥0, ∀ {x y : E} (σ : Path x y), IsBVPath σ →
    (cost σ : ℝ≥0∞) ≤ k * pathLength σ

/-- In a separated extended metric space, a path has length zero exactly
when it is constant. -/
theorem pathLength_eq_zero_iff {C : Type*} [EMetricSpace C] {x y : C} (σ : Path x y) :
    pathLength σ = 0 ↔ ∀ t, σ t = x := by
  constructor
  · intro h t
    have h2 := (eVariationOn.eq_zero_iff σ.extend).mp h
    calc σ t = σ.extend t := (Path.extend_apply σ t.2).symm
      _ = σ.extend 0 := edist_eq_zero.mp (h2 _ t.2 _ ⟨le_rfl, zero_le_one⟩)
      _ = x := Path.extend_zero σ
  · intro h
    exact (eVariationOn.eq_zero_iff σ.extend).mpr (fun a ha b hb => by
      rw [Path.extend_apply σ ha, Path.extend_apply σ hb, h _, h _]
      exact edist_self _)

/-- In a separated extended metric space, the real length of an
admissible path is zero exactly when the path is constant. -/
theorem pathLength_toNNReal_eq_zero_iff {C : Type*} [EMetricSpace C] {x y : C}
    {σ : Path x y} (h : IsBVPath σ) : (pathLength σ).toNNReal = 0 ↔ ∀ t, σ t = x := by
  rw [ENNReal.toNNReal_eq_zero_iff]
  constructor
  · rintro (h0 | htop)
    · exact (pathLength_eq_zero_iff σ).mp h0
    · exact absurd htop (ne_top_of_lt ((isBVPath_iff_pathLength_lt_top σ).mp h))
  · intro hforall
    exact Or.inl ((pathLength_eq_zero_iff σ).mpr hforall)

/-- Length is monotone under concatenation with a suffix. -/
theorem pathLength_le_pathLength_trans {C : Type*} [PseudoEMetricSpace C] {x y z : C}
    (σ₁ : Path x y) (σ₂ : Path y z) : pathLength σ₁ ≤ pathLength (σ₁.trans σ₂) := by
  rw [pathLength_trans]
  exact le_self_add

/-- The real length of admissible paths is monotone under concatenation with a suffix. -/
theorem pathLength_toNNReal_le_trans {C : Type*} [PseudoEMetricSpace C] {x y z : C}
    {σ₁ : Path x y} {σ₂ : Path y z} (h₁ : IsBVPath σ₁) (h₂ : IsBVPath σ₂) :
    (pathLength σ₁).toNNReal ≤ (pathLength (σ₁.trans σ₂)).toNNReal := by
  have hne : pathLength (σ₁.trans σ₂) ≠ ⊤ :=
    ne_top_of_lt ((isBVPath_iff_pathLength_lt_top _).mp (IsBVPath.trans h₁ h₂))
  exact ENNReal.toNNReal_mono hne (pathLength_le_pathLength_trans σ₁ σ₂)

/-- The real length is at most the extended length. -/
theorem coe_toNNReal_pathLength_le {C : Type*} [PseudoEMetricSpace C] {x y : C}
    (σ : Path x y) : ((pathLength σ).toNNReal : ℝ≥0∞) ≤ 1 * pathLength σ := by
  rw [one_mul]
  exact ENNReal.coe_toNNReal_le_self

/-- Path length is a KF cost on every free set. As a total extension it
returns `0` on a path of infinite length (`toNNReal` of `⊤`). -/
noncomputable def KFCost.length {E : Type*} [MetricSpace E] (F : Set E) : KFCost F where
  cost σ := (pathLength σ).toNNReal
  cost_eq_zero_iff _ hσ _ := pathLength_toNNReal_eq_zero_iff hσ
  cost_le_cost_trans _ _ h₁ h₂ := pathLength_toNNReal_le_trans h₁ h₂
  exists_le_mul_pathLength := ⟨1, fun σ _ => coe_toNNReal_pathLength_le σ⟩

/-- BV-sequential continuity of a KF cost at `σ` (KF p. 22): along every sequence of
admissible collision-free paths converging to `σ` in `bvDist`, the costs converge to the
cost of `σ`. The base path `σ` is arbitrary here; the source reading takes it admissible
and collision free. -/
def KFCost.BVContinuousAt {E : Type*} [NormedAddCommGroup E] {F : Set E} (c : KFCost F)
    {x y : E} (σ : Path x y) : Prop :=
  ∀ (xs ys : ℕ → E) (σs : ∀ n, Path (xs n) (ys n)), (∀ n, IsBVPath (σs n) ∧ ∀ t, σs n t ∈ F) →
    Tendsto (fun n => bvDist (σs n) σ) atTop (𝓝 0) →
      Tendsto (fun n => (c.cost (σs n) : ℝ≥0∞)) atTop (𝓝 (c.cost σ))

/-- Robust optimality (KF p. 22) for a general KF cost: a feasible path with weak
`δ`-clearance for some `δ > 0` (selected root-BV reading), at which the cost is
BV-sequentially continuous, and whose cost is minimal among feasible paths. -/
def RegionProblem.IsRobustlyOptimal {E : Type*} [NormedAddCommGroup E] (P : RegionProblem E)
    (c : KFCost P.free) {y : E} (σ : Path P.init y) : Prop :=
  P.IsFeasiblePath σ ∧ (∃ δ > 0, WeakClearance P.free δ σ) ∧ c.BVContinuousAt σ ∧
    ∀ (y' : E) (σ' : Path P.init y'), P.IsFeasiblePath σ' → c.cost σ ≤ c.cost σ'

/-- A robustly optimal path makes the problem robustly feasible: the end of its homotopy
is a strongly clear feasible path with the same endpoints. -/
theorem RegionProblem.IsRobustlyOptimal.robustlyFeasible {E : Type*} [NormedAddCommGroup E]
    {P : RegionProblem E} {c : KFCost P.free} {y : E} {σ : Path P.init y}
    (h : P.IsRobustlyOptimal c σ) : P.RobustlyFeasible := by
  obtain ⟨hFeas, hWeak, _, _⟩ := h
  obtain ⟨δ, hδpos, hW⟩ := hWeak
  obtain ⟨σ', H, hStrong, hBV, _, _⟩ := hW
  have heq : H.eval 1 = σ' := Path.Homotopy.eval_one H
  obtain ⟨hbv1, hmem1⟩ := hBV 1
  rw [heq] at hbv1 hmem1
  exact ⟨y, σ', ⟨hbv1, hmem1, hFeas.2.2⟩, δ, hδpos, hStrong⟩

end Cslib.Planning.MotionPlanning

namespace Cslib.Planning.MotionPlanning.SamplingPlanners

/-! ## Geometric realization of native walks -/

/-- The forward geometric realization of a native directed walk: the vertex sequence
joined by straight segments `Path.segment`, each parameterized on `[0, 1]`, composed left
to right with `Path.trans`. The zero-edge walk realizes the constant path. This is a
fixed parameterization convention, not a planner answer. -/
noncomputable def PPath.realize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {edges : List (E × E)} {u v : E} {k : ℕ} : PPath edges u v k → Path u v
  | .refl _ => Path.refl _
  | .step p _ => p.realize.trans (Path.segment _ _)

/-- The zero-edge walk realizes the constant path. -/
theorem PPath.realize_refl {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {edges : List (E × E)} (v : E) : (PPath.refl (edges := edges) v).realize = Path.refl v := by
  rfl

/-- A realized walk has finite variation. -/
theorem PPath.isBVPath_realize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {edges : List (E × E)} {u v : E} {k : ℕ} (p : PPath edges u v k) : IsBVPath p.realize := by
  induction p with
  | refl =>
    rw [PPath.realize_refl, isBVPath_iff_pathLength_lt_top, pathLength_refl]
    exact ENNReal.zero_lt_top
  | step p _ ih =>
    change IsBVPath (p.realize.trans (Path.segment _ _))
    exact IsBVPath.trans ih (isBVPath_segment _ _)

/-- Polyline length splits off the last edge of an appended pair. -/
private theorem polyLength_append_pair {C : Type*} [PseudoEMetricSpace C]
    (l : List C) (a b : C) :
    polyLength (l ++ [a, b]) = polyLength (l ++ [a]) + edist a b := by
  induction l with
  | nil => simp only [List.nil_append, polyLength, add_zero, zero_add]
  | cons x l ih =>
    cases l with
    | nil => simp only [List.cons_append, List.nil_append, polyLength, add_zero]
    | cons y rest =>
      simp only [List.cons_append] at ih ⊢
      simp only [polyLength] at ih ⊢
      rw [ih]
      exact (add_assoc _ _ _).symm

/-- Every walk's vertex list ends with its target. -/
private theorem verts_eq_append_last {C : Type} {edges : List (C × C)} {u v : C} {k : ℕ}
    (p : PPath edges u v k) : ∃ l, p.verts = l ++ [v] := by
  cases p with
  | refl => exact ⟨[], by rw [PPath.verts_refl, List.nil_append]⟩
  | step p hmem => exact ⟨p.verts, PPath.verts_step p hmem⟩

/-- The length of a realized walk is the polyline length of its vertex sequence. -/
theorem PPath.pathLength_realize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {edges : List (E × E)} {u v : E} {k : ℕ} (p : PPath edges u v k) :
    pathLength p.realize = polyLength p.verts := by
  induction p with
  | refl =>
    simp only [PPath.realize_refl, PPath.verts_refl, pathLength_refl, polyLength]
  | step p _ ih =>
    obtain ⟨l, hl⟩ := verts_eq_append_last p
    change pathLength (p.realize.trans (Path.segment _ _)) = _
    rw [PPath.verts_step, hl, List.append_assoc, List.cons_append, List.nil_append,
      polyLength_append_pair, pathLength_trans, ih, pathLength_segment, hl]

/-- Points of a concatenated path lie in one of the factors. -/
private theorem trans_mem_of_mem_factors {C : Type*} [TopologicalSpace C] {x y z : C}
    {γ₁ : Path x y} {γ₂ : Path y z} {F : Set C}
    (h₁ : ∀ t, γ₁ t ∈ F) (h₂ : ∀ t, γ₂ t ∈ F) (t : unitInterval) :
    (γ₁.trans γ₂) t ∈ F := by
  have hmem : (γ₁.trans γ₂) t ∈ Set.range γ₁ ∪ Set.range γ₂ := by
    rw [← Path.trans_range]
    exact ⟨t, rfl⟩
  rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]
    exact h₁ s
  · rw [← hs]
    exact h₂ s

/-- Collision safety: if every edge in the graph has its straight
segment in `F`, a walk from a point of `F` realizes a path in `F`. -/
theorem PPath.realize_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {edges : List (E × E)} {F : Set E} {u v : E} {k : ℕ} (hu : u ∈ F)
    (hE : ∀ e ∈ edges, segment ℝ e.1 e.2 ⊆ F) (p : PPath edges u v k) :
    ∀ t, p.realize t ∈ F := by
  induction p with
  | refl =>
    intro t
    change u ∈ F
    exact hu
  | step p hmem ih =>
    intro t
    have htrans : (PPath.step p hmem).realize = p.realize.trans (Path.segment _ _) := rfl
    rw [htrans]
    refine trans_mem_of_mem_factors ih ?_ t
    intro s
    have h2 (a b : E) : (Path.segment a b) s ∈ segment ℝ a b := by
      have hm : (Path.segment a b) s ∈ Set.range (Path.segment a b) := Set.mem_range_self s
      rwa [Path.range_segment] at hm
    exact hE _ hmem (h2 _ _)

/-! ## Graph costs -/

/-- The shared geometric graph-walk cost: the infimum of `c` over the forward realizations
of exactly the native directed walks from `start` to a vertex of `V` in `T`. Repeated
vertices are allowed; with no such walk the value is `⊤`. -/
noncomputable def graphBestCost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ∀ {x y : E}, Path x y → ℝ≥0∞) (V : List E) (edges : List (E × E)) (start : E)
    (T : Set E) : ℝ≥0∞ :=
  ⨅ (v : E) (_ : v ∈ V) (_ : v ∈ T) (k : ℕ) (p : PPath edges start v k), c p.realize

/-- Enlarging the terminal set can only lower the graph cost; in particular the
closure-of-goal view is at most the goal view. -/
theorem graphBestCost_anti {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ∀ {x y : E}, Path x y → ℝ≥0∞) (V : List E) (edges : List (E × E)) (start : E)
    {T T' : Set E} (h : T ⊆ T') :
    graphBestCost c V edges start T' ≤ graphBestCost c V edges start T := by
  unfold graphBestCost
  refine le_iInf fun v => le_iInf fun hvV => le_iInf fun hvT => ?_
  exact iInf_le_of_le v (iInf_le_of_le hvV (iInf_le_of_le (h hvT) le_rfl))

/-- For a finite-valued cost, the graph cost is finite exactly on graph success. -/
theorem graphBestCost_coe_lt_top_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ∀ {x y : E}, Path x y → ℝ≥0) (V : List E) (edges : List (E × E)) (start : E)
    (T : Set E) :
    graphBestCost (fun σ => (c σ : ℝ≥0∞)) V edges start T < ⊤ ↔ GoalReached V edges start T := by
  constructor
  · intro hlt
    unfold graphBestCost at hlt
    obtain ⟨v, hv⟩ := iInf_lt_top.mp hlt
    obtain ⟨hvV, hv2⟩ := iInf_lt_top.mp hv
    obtain ⟨hvT, hv3⟩ := iInf_lt_top.mp hv2
    obtain ⟨k, hv4⟩ := iInf_lt_top.mp hv3
    obtain ⟨p, _⟩ := iInf_lt_top.mp hv4
    exact ⟨v, hvV, hvT, k, ⟨p⟩⟩
  · rintro ⟨v, hvV, hvT, k, ⟨p⟩⟩
    unfold graphBestCost
    have hle : (⨅ (v : E) (_ : v ∈ V) (_ : v ∈ T) (k : ℕ) (p : PPath edges start v k),
        ((c p.realize : ℝ≥0) : ℝ≥0∞)) ≤ ((c p.realize : ℝ≥0) : ℝ≥0∞) :=
      iInf_le_of_le v (iInf_le_of_le hvV (iInf_le_of_le hvT (iInf_le_of_le k
        (iInf_le_of_le p le_rfl))))
    exact lt_of_le_of_lt hle ENNReal.coe_lt_top

/-- The geometric length cost is finite exactly on graph success. -/
theorem graphBestCost_pathLength_lt_top_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : List E) (edges : List (E × E)) (start : E) (T : Set E) :
    graphBestCost (fun σ => pathLength σ) V edges start T < ⊤ ↔
      GoalReached V edges start T := by
  have hfin : ∀ l : List E, polyLength l < ⊤ := by
    intro l
    induction l using polyLength.induct with
    | case1 => exact ENNReal.zero_lt_top
    | case2 _ => exact ENNReal.zero_lt_top
    | case3 a b rest ih =>
      simp only [polyLength]
      exact ENNReal.add_lt_top.mpr ⟨edist_lt_top a b, ih⟩
  constructor
  · intro hlt
    unfold graphBestCost at hlt
    obtain ⟨v, hv⟩ := iInf_lt_top.mp hlt
    obtain ⟨hvV, hv2⟩ := iInf_lt_top.mp hv
    obtain ⟨hvT, hv3⟩ := iInf_lt_top.mp hv2
    obtain ⟨k, hv4⟩ := iInf_lt_top.mp hv3
    obtain ⟨p, _⟩ := iInf_lt_top.mp hv4
    exact ⟨v, hvV, hvT, k, ⟨p⟩⟩
  · rintro ⟨v, hvV, hvT, k, ⟨p⟩⟩
    unfold graphBestCost
    have hplt : pathLength p.realize < ⊤ := by
      rw [PPath.pathLength_realize p]
      exact hfin p.verts
    have hle : (⨅ (v : E) (_ : v ∈ V) (_ : v ∈ T) (k : ℕ) (p : PPath edges start v k),
        pathLength p.realize) ≤ pathLength p.realize :=
      iInf_le_of_le v (iInf_le_of_le hvV (iInf_le_of_le hvT (iInf_le_of_le k
        (iInf_le_of_le p le_rfl))))
    exact lt_of_le_of_lt hle hplt

/-- Appending a vertex does not decrease `polyLength`. -/
private theorem polyLength_le_append_singleton {C : Type*} [PseudoEMetricSpace C]
    (l : List C) (v : C) : polyLength l ≤ polyLength (l ++ [v]) := by
  induction l using polyLength.induct with
  | case1 => exact le_rfl
  | case2 a => simp only [polyLength, List.singleton_append, zero_le]
  | case3 a b rest ih =>
    simp only [polyLength, List.cons_append]
    exact add_le_add_right ih _

/-- Any vertex on a walk is reachable by a prefix with no larger `polyLength`. -/
private theorem PPath_prefix_le {C : Type} [PseudoEMetricSpace C] {edges : List (C × C)}
    {u w : C} {k : ℕ} (p : PPath edges u w k) {v : C} (hmem : v ∈ p.verts) :
    ∃ (k' : ℕ) (q : PPath edges u v k'), k' ≤ k ∧ polyLength q.verts ≤ polyLength p.verts := by
  induction p with
  | refl =>
    have hv : v = _ := List.mem_singleton.mp (PPath.verts_refl _ ▸ hmem)
    subst hv
    exact ⟨0, PPath.refl _, le_rfl, le_rfl⟩
  | step p hmem2 ih =>
    rw [PPath.verts_step] at hmem
    rcases List.mem_append.mp hmem with hleft | hright
    · obtain ⟨k', q, hk', hcost⟩ := ih hleft
      refine ⟨k', q, le_trans hk' (Nat.le_succ _), ?_⟩
      calc polyLength q.verts ≤ polyLength p.verts :=
            hcost
        _ ≤ polyLength (p.verts ++ [_]) :=
            polyLength_le_append_singleton p.verts _
        _ = polyLength (PPath.step p hmem2).verts := by rw [PPath.verts_step]
    · have hv : v = _ := List.mem_singleton.mp hright
      subst hv
      exact ⟨_, PPath.step p hmem2, le_rfl, le_rfl⟩

/-- `polyLength` of an append adds the last edge. -/
private theorem polyLength_append_eq {C : Type*} [PseudoEMetricSpace C] (l : List C)
    (h : l ≠ []) (v : C) : polyLength (l ++ [v]) = polyLength l + edist (l.getLast h) v := by
  induction l using polyLength.induct with
  | case1 => exact absurd rfl h
  | case2 a =>
    simp only [polyLength, List.singleton_append, List.getLast_singleton, zero_add, add_zero]
  | case3 a b rest ih =>
    simp only [polyLength, List.cons_append, List.getLast_cons_cons]
    have hcons : (b :: rest) ++ [v] = b :: (rest ++ [v]) := rfl
    have hne : b :: rest ≠ [] := by simp
    rw [← hcons, ih hne]
    ring

/-- The last vertex of a walk is its endpoint. -/
private theorem PPath_verts_getLast {C : Type} {edges : List (C × C)} {u v : C} {k : ℕ}
    (p : PPath edges u v k) : p.verts.getLast? = some v := by
  induction p with
  | refl => rw [PPath.verts_refl, List.getLast?_singleton]
  | step p _ _ => rw [PPath.verts_step, List.getLast?_concat]

/-- `polyLength` append via `getLast?`. -/
private theorem polyLength_append_eq_some {C : Type*} [PseudoEMetricSpace C] (l : List C)
    {w v : C} (hlast : l.getLast? = some w) :
    polyLength (l ++ [v]) = polyLength l + edist w v := by
  have h : l ≠ [] := by
    intro heq
    rw [heq] at hlast
    cases hlast
  have hget : l.getLast? = some (l.getLast h) := List.getLast?_eq_some_getLast h
  have hw : l.getLast h = w := Option.some_inj.mp (hget.symm.trans hlast)
  rw [polyLength_append_eq l h v, hw]

/-- Extending a walk adds the new edge length. -/
private theorem PPath_polyLength_step {C : Type} [PseudoEMetricSpace C] {edges : List (C × C)}
    {u w v : C} {k : ℕ} (p : PPath edges u w k) (hmem : (w, v) ∈ edges) :
    polyLength (PPath.step p hmem).verts = polyLength p.verts + edist w v := by
  rw [PPath.verts_step]
  exact polyLength_append_eq_some p.verts (PPath_verts_getLast p)

/-- A walk with a repeated vertex shortens with no larger `polyLength`. -/
private theorem PPath_shorten_of_not_nodup {C : Type} [PseudoEMetricSpace C]
    {edges : List (C × C)} {u v : C} {k : ℕ} (p : PPath edges u v k)
    (h : ¬ p.verts.Nodup) :
    ∃ (k' : ℕ) (q : PPath edges u v k'), k' < k ∧ polyLength q.verts ≤ polyLength p.verts := by
  induction p with
  | refl =>
    have hnod : (PPath.refl (edges := edges) u).verts.Nodup := by simp [PPath.verts_refl]
    exact absurd hnod h
  | step p hmem ih =>
    rename_i w v k
    classical
    by_cases hsub : p.verts.Nodup
    · have hmemV : v ∈ p.verts := by
        by_contra hnot
        have houter : (PPath.step p hmem).verts.Nodup := by
          rw [PPath.verts_step]
          refine List.nodup_append.mpr ⟨hsub, by simp, ?_⟩
          intro a ha b hb
          have hbeq : b = v := List.mem_singleton.mp hb
          subst hbeq
          exact fun heq => hnot (heq ▸ ha)
        exact h houter
      obtain ⟨k', q, hk', hcost⟩ := PPath_prefix_le p hmemV
      refine ⟨k', q, Nat.lt_succ_of_le hk', ?_⟩
      calc polyLength q.verts ≤ polyLength p.verts := hcost
        _ ≤ polyLength (p.verts ++ [_]) := polyLength_le_append_singleton p.verts _
        _ = polyLength (PPath.step p hmem).verts := by rw [PPath.verts_step]
    · obtain ⟨k', q', hk', hcost'⟩ := ih hsub
      refine ⟨k' + 1, PPath.step q' hmem, Nat.succ_lt_succ hk', ?_⟩
      rw [PPath_polyLength_step q' hmem, PPath_polyLength_step p hmem]
      exact add_le_add_left hcost' _

/-- Every walk shortens to a `Nodup` walk with no larger `polyLength`. -/
private theorem PPath_exists_nodup_le {C : Type} [PseudoEMetricSpace C]
    {edges : List (C × C)} {u v : C} {k : ℕ} (p : PPath edges u v k) :
    ∃ (k' : ℕ) (q : PPath edges u v k'),
      q.verts.Nodup ∧ polyLength q.verts ≤ polyLength p.verts := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    classical
    by_cases hnod : p.verts.Nodup
    · exact ⟨k, p, hnod, le_rfl⟩
    · obtain ⟨k', q', hk', hcost'⟩ := PPath_shorten_of_not_nodup p hnod
      obtain ⟨k'', q'', hnod'', hcost''⟩ := ih k' hk' q'
      exact ⟨k'', q'', hnod'', le_trans hcost'' hcost'⟩

/-- The subtype of elements appearing in a list is finite. -/
private theorem finite_mem_list {α : Type*} (l : List α) : Finite {x // x ∈ l} := by
  have hsurj : Function.Surjective (fun i : Fin l.attach.length => l.attach[i]'i.isLt) := by
    intro x
    have hmem : x ∈ l.attach := List.mem_attach l x
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨i, hi⟩, heq⟩
  exact Finite.of_surjective _ hsurj

/-- Lists of bounded length over a finite type are finite. -/
private theorem finite_list_length_le {α : Type*} [Finite α] (n : ℕ) :
    Finite { l : List α // l.length ≤ n } := by
  induction n with
  | zero =>
    have hsurj : Function.Surjective (fun _ : Unit =>
      (⟨[], by simp⟩ : { l : List α // l.length ≤ 0 })) := by
      intro x
      have h0 : x.val.length = 0 := Nat.le_zero.mp x.property
      have heq : x.val = [] := List.length_eq_zero_iff.mp h0
      exact ⟨(), Subtype.ext heq.symm⟩
    exact Finite.of_surjective _ hsurj
  | succ n ih =>
    have hIH := ih
    let f : Option (α × { l : List α // l.length ≤ n }) → { l : List α // l.length ≤ n + 1 } :=
      fun o => match o with
        | none => ⟨[], by simp⟩
        | some (a, l) => ⟨a :: l.val, by have h := l.property; simp only [List.length_cons]; omega⟩
    have hsurj : Function.Surjective f := by
      intro x
      cases x with
      | mk l h =>
        cases l with
        | nil => exact ⟨none, rfl⟩
        | cons a t =>
          have ht : t.length ≤ n := by simp only [List.length_cons] at h; omega
          exact ⟨some (a, ⟨t, ht⟩), rfl⟩
    exact Finite.of_surjective f hsurj

/-- Every vertex of a walk is the start or an endpoint of an edge. -/
private theorem PPath_verts_subset {C : Type} {edges : List (C × C)} {start : C} {v : C} {k : ℕ}
    (p : PPath edges start v k) :
    p.verts ⊆ start :: (edges.map Prod.fst ++ edges.map Prod.snd) := by
  induction p with
  | refl =>
    intro x hx
    rw [PPath.verts_refl] at hx
    have heq : x = _ := List.mem_singleton.mp hx
    subst heq
    exact List.mem_cons_self
  | step p hmem ih =>
    rename_i w v k
    intro x hx
    rw [PPath.verts_step] at hx
    rcases List.mem_append.mp hx with hleft | hright
    · exact ih hleft
    · have heq : x = v := List.mem_singleton.mp hright
      rw [heq]
      have hmap : v ∈ edges.map Prod.snd := List.mem_map.mpr ⟨(w, v), hmem, rfl⟩
      have happ : v ∈ edges.map Prod.fst ++ edges.map Prod.snd := List.mem_append_right _ hmap
      exact List.mem_cons_of_mem _ happ

/-- On graph success, the geometric length cost is attained by a walk without repeated
vertices (cycle removal). -/
theorem exists_pathLength_realize_eq_graphBestCost {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V : List E} {edges : List (E × E)} {start : E} {T : Set E}
    (h : GoalReached V edges start T) :
    ∃ v ∈ V, v ∈ T ∧ ∃ (k : ℕ) (p : PPath edges start v k), p.verts.Nodup ∧
      pathLength p.realize = graphBestCost (fun σ => pathLength σ) V edges start T := by
  obtain ⟨v₀, hvV₀, hvT₀, _, ⟨p₀⟩⟩ := h
  obtain ⟨k₁, q₁, hNodup₁, _⟩ := PPath_exists_nodup_le p₀
  let verts₀ : List E := start :: (edges.map Prod.fst ++ edges.map Prod.snd)
  have hFinA : Finite { x // x ∈ verts₀ } := finite_mem_list verts₀
  have hFinB : Finite { l : List { x // x ∈ verts₀ } // l.length ≤ verts₀.length } :=
    finite_list_length_le verts₀.length
  let S : Set ℝ≥0∞ := { x | ∃ v ∈ V, v ∈ T ∧ ∃ (k : ℕ) (p : PPath edges start v k),
    p.verts.Nodup ∧ x = pathLength p.realize }
  have hSub : S ⊆ Set.range (fun l : { l : List { x // x ∈ verts₀ } // l.length ≤ verts₀.length } =>
    polyLength (l.val.map Subtype.val)) := by
    intro x hx
    obtain ⟨_, _, _, _, p, hNodup, rfl⟩ := hx
    have hSubset : p.verts ⊆ verts₀ := PPath_verts_subset p
    have hLen : p.verts.length ≤ verts₀.length := hNodup.length_le_of_subset hSubset
    have hMem : ∀ a ∈ p.verts, a ∈ verts₀ := fun a ha => hSubset ha
    have hLen' : (p.verts.pmap (fun x h => (⟨x, h⟩ : { x // x ∈ verts₀ })) hMem).length ≤
      verts₀.length := by
      rw [List.length_pmap]
      exact hLen
    have hMap : ((p.verts.pmap (fun x h => (⟨x, h⟩ : { x // x ∈ verts₀ })) hMem).map
      Subtype.val) = p.verts := by
      rw [List.map_pmap]
      have heq : (fun a h => Subtype.val (⟨a, h⟩ : { x // x ∈ verts₀ })) = fun a _ => a := rfl
      rw [heq, List.pmap_eq_map]
      simp
    refine ⟨⟨p.verts.pmap (fun x h => (⟨x, h⟩ : { x // x ∈ verts₀ })) hMem, hLen'⟩, ?_⟩
    change polyLength (((p.verts.pmap (fun x h => (⟨x, h⟩ : { x // x ∈ verts₀ })) hMem).map
      Subtype.val)) = pathLength p.realize
    rw [hMap, PPath.pathLength_realize]
  have hFinRange : (Set.range
      (fun l : { l : List { x // x ∈ verts₀ } // l.length ≤ verts₀.length } =>
        polyLength (l.val.map Subtype.val))).Finite := Set.finite_range _
  have hFin : S.Finite := hFinRange.subset hSub
  have hNe : S.Nonempty := ⟨pathLength q₁.realize, v₀, hvV₀, hvT₀, k₁, q₁, hNodup₁, rfl⟩
  have hFinS : Finite ↥S := hFin
  have hNeS : Nonempty ↥S := hNe.to_subtype
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min (fun x : ↥S => x.val)
  obtain ⟨vStar, hvVStar, hvTStar, kStar, pStar, hNodupStar, hxStar⟩ := x₀.property
  have hLe1 : (x₀.val : ℝ≥0∞) ≤ graphBestCost (fun σ => pathLength σ) V edges start T := by
    unfold graphBestCost
    refine le_iInf fun v => le_iInf fun hvV => le_iInf fun hvT => le_iInf fun k =>
      le_iInf fun p => ?_
    obtain ⟨k', q', hNodup', hcost'⟩ := PPath_exists_nodup_le p
    have hMemS : pathLength q'.realize ∈ S := ⟨v, hvV, hvT, k', q', hNodup', rfl⟩
    have hle1 : (x₀.val : ℝ≥0∞) ≤ pathLength q'.realize := hx₀ ⟨_, hMemS⟩
    have hle2 : pathLength q'.realize ≤ pathLength p.realize := by
      rw [PPath.pathLength_realize q', PPath.pathLength_realize p]
      exact hcost'
    exact le_trans hle1 hle2
  have hLe2 : graphBestCost (fun σ => pathLength σ) V edges start T ≤ (x₀.val : ℝ≥0∞) := by
    rw [hxStar]
    unfold graphBestCost
    exact iInf_le_of_le vStar (iInf_le_of_le hvVStar (iInf_le_of_le hvTStar (iInf_le_of_le kStar
      (iInf_le_of_le pStar le_rfl))))
  have hEq : (x₀.val : ℝ≥0∞) = graphBestCost (fun σ => pathLength σ) V edges start T :=
    le_antisymm hLe1 hLe2
  exact ⟨vStar, hvVStar, hvTStar, kStar, pStar, hNodupStar, hxStar.symm.trans hEq⟩

/-- The geometric lower bound: when the edges are straight segments in the free set and
the terminal set lies in the closure of the goal, the cost of a robustly optimal path is
at most the graph cost. -/
theorem _root_.Cslib.Planning.MotionPlanning.RegionProblem.IsRobustlyOptimal.cost_le_graphBestCost
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : RegionProblem E}
    {c : KFCost P.free} {y : E} {σ : Path P.init y} (h : P.IsRobustlyOptimal c σ)
    (V : List E) {edges : List (E × E)} (hE : ∀ e ∈ edges, segment ℝ e.1 e.2 ⊆ P.free)
    {T : Set E} (hT : T ⊆ closure P.goal) :
    (c.cost σ : ℝ≥0∞) ≤ graphBestCost (fun γ => (c.cost γ : ℝ≥0∞)) V edges P.init T := by
  obtain ⟨_, _, _, hmin⟩ := h
  unfold graphBestCost
  refine le_iInf fun v => le_iInf fun hvV => le_iInf fun hvT => le_iInf fun k =>
    le_iInf fun p => ?_
  have hFeas : P.IsFeasiblePath p.realize :=
    ⟨PPath.isBVPath_realize p, PPath.realize_mem P.init_mem hE p, hT hvT⟩
  have hle : c.cost σ ≤ c.cost p.realize := hmin v p.realize hFeas
  exact ENNReal.coe_le_coe.mpr hle

/-- The named source-agreement interface for exact source minimum-cost claims. A source
solution class `S` of paths from `start` is bound to the native graph's realized walks into
`T` when every realized walk is a source solution, every source solution is dominated in
cost by a realized walk, and, on graph success, a realized walk attains the infimum of `c`
over `S`, so that the source infimum is an attained minimum. These fields are vocabulary: a
source result discharges them for its own cost and solution class. -/
structure GraphSourceAgreement {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ∀ {x y : E}, Path x y → ℝ≥0∞) (V : List E) (edges : List (E × E)) (start : E)
    (T : Set E) (S : Set (Σ y : E, Path start y)) : Prop where
  /-- Every realized walk into `T` is a source solution. -/
  realize_mem : ∀ v ∈ V, v ∈ T → ∀ (k : ℕ) (p : PPath edges start v k),
    (⟨v, p.realize⟩ : Σ y : E, Path start y) ∈ S
  /-- Every source solution is dominated in cost by a realized walk into `T`. -/
  exists_le : ∀ s ∈ S, ∃ v ∈ V, v ∈ T ∧ ∃ (k : ℕ) (p : PPath edges start v k),
    c p.realize ≤ c s.2
  /-- On graph success, a realized walk into `T` attains the infimum of `c` over `S`. -/
  exists_realize_eq_iInf : GoalReached V edges start T →
    ∃ v ∈ V, v ∈ T ∧ ∃ (k : ℕ) (p : PPath edges start v k), c p.realize = ⨅ s ∈ S, c s.2

/-- Under the agreement interface, the source infimum is the graph cost. -/
theorem GraphSourceAgreement.iInf_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ∀ {x y : E}, Path x y → ℝ≥0∞} {V : List E} {edges : List (E × E)} {start : E}
    {T : Set E} {S : Set (Σ y : E, Path start y)} (h : GraphSourceAgreement c V edges start T S) :
    (⨅ s ∈ S, c s.2) = graphBestCost c V edges start T := by
  apply le_antisymm
  · unfold graphBestCost
    refine le_iInf fun v => le_iInf fun hvV => le_iInf fun hvT => le_iInf fun k =>
      le_iInf fun p => ?_
    have hmem := h.realize_mem v hvV hvT k p
    exact iInf_le_of_le ⟨v, p.realize⟩ (iInf_le_of_le hmem le_rfl)
  · refine le_iInf fun s => le_iInf fun hs => ?_
    obtain ⟨v, hvV, hvT, k, p, hle⟩ := h.exists_le s hs
    unfold graphBestCost
    exact le_trans (iInf_le_of_le v (iInf_le_of_le hvV (iInf_le_of_le hvT
      (iInf_le_of_le k (iInf_le_of_le p le_rfl))))) hle

/-- Under the agreement interface, on graph success the source minimum is attained by a
realized walk whose cost is the graph cost. -/
theorem GraphSourceAgreement.exists_realize_eq_graphBestCost {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ∀ {x y : E}, Path x y → ℝ≥0∞} {V : List E}
    {edges : List (E × E)} {start : E} {T : Set E} {S : Set (Σ y : E, Path start y)}
    (h : GraphSourceAgreement c V edges start T S) (hs : GoalReached V edges start T) :
    ∃ v ∈ V, v ∈ T ∧ ∃ (k : ℕ) (p : PPath edges start v k),
      c p.realize = graphBestCost c V edges start T := by
  obtain ⟨v, hvV, hvT, k, p, hp⟩ := h.exists_realize_eq_iInf hs
  exact ⟨v, hvV, hvT, k, p, hp.trans h.iInf_eq⟩

/-! ## Native length processes -/

/-- The best geometric length of an sPRM walk into `T` at raw sample size `N`. -/
noncomputable def sprmBestCost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (O : Oracles E) (start : E) (T : Set E) (N : ℕ) (ω : ℕ → E) : ℝ≥0∞ :=
  graphBestCost (fun σ => pathLength σ) (sprmVertices O start (rawPrefix N ω))
    (sprmEdges O start (rawPrefix N ω)) start T

/-- The best geometric length of a PRM* walk into `T` at raw sample size `N`. -/
noncomputable def prmStarBestCost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (O : Oracles E) (radiusOf : ℕ → ℚ) (start : E) (T : Set E) (N : ℕ)
    (ω : ℕ → E) : ℝ≥0∞ :=
  graphBestCost (fun σ => pathLength σ) (prmStarVertices O start (rawPrefix N ω))
    (prmStarEdges O radiusOf start (rawPrefix N ω)) start T

/-- The best geometric length of an RRT walk into `T` at raw sample size `N`. -/
noncomputable def rrtBestCost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (O : Oracles E) (start : E) (T : Set E) (N : ℕ) (ω : ℕ → E) : ℝ≥0∞ :=
  graphBestCost (fun σ => pathLength σ) (rrt O start (rawPrefix N ω)).1
    (rrt O start (rawPrefix N ω)).2 start T

/-- The best geometric length of an RRT* walk into `T` at raw sample size `N`. This is a
geometric length, not the native rational cost table. -/
noncomputable def rrtStarBestCost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (O : Oracles E) (radiusOf : ℕ → ℚ) (start : E) (T : Set E) (N : ℕ)
    (ω : ℕ → E) : ℝ≥0∞ :=
  graphBestCost (fun σ => pathLength σ) (rrtStar O radiusOf start (rawPrefix N ω)).1
    (rrtStar O radiusOf start (rawPrefix N ω)).2.1 start T

/-- `List.getD` agrees with `getElem` on valid indices. -/
private theorem getD_eq_getElem_of_lt {α : Type*} (l : List α) (m : ℕ) (d : α)
    (h : m < l.length) : l.getD m d = l[m]'h := by
  revert m
  induction l with
  | nil => intro m h; simp at h
  | cons x xs ih =>
    intro m h
    cases m with
    | zero => rw [List.getD_cons_zero, List.getElem_cons_zero]
    | succ n =>
      have h' : n < xs.length := by simp only [List.length_cons] at h; omega
      rw [List.getD_cons_succ, List.getElem_cons_succ]
      exact ih n h'

/-- `List.getD` returns the default on out-of-range indices. -/
private theorem getD_eq_default_of_le {α : Type*} (l : List α) (m : ℕ) (d : α)
    (h : l.length ≤ m) : l.getD m d = d := by
  revert m
  induction l with
  | nil => intro m h; rw [List.getD_nil]
  | cons x xs ih =>
    intro m h
    cases m with
    | zero => simp only [List.length_cons] at h; omega
    | succ n =>
      have h' : xs.length ≤ n := by simp only [List.length_cons] at h; omega
      rw [List.getD_cons_succ]
      exact ih n h'

/-- The vertex list of a `PPath` has length `k + 1`. -/
private theorem length_verts {C : Type} {Es : List (C × C)} {u v : C} {k : ℕ}
    (p : PPath Es u v k) : p.verts.length = k + 1 := by
  induction p with
  | refl => simp [PPath.verts_refl]
  | step p _hmem ih => simp [PPath.verts_step, ih]

/-- The first vertex of a `PPath` is its source. -/
private theorem verts_get_zero {C : Type} {Es : List (C × C)} {u v : C} {k : ℕ}
    (p : PPath Es u v k) (h : 0 < p.verts.length) : p.verts[0]'h = u := by
  revert h
  induction p with
  | refl => intro h; simp [PPath.verts_refl]
  | step p _hmem ih =>
    intro h
    have h0 : 0 < p.verts.length := by rw [length_verts p]; omega
    simp only [PPath.verts_step, List.getElem_append_left h0]
    exact ih h0

/-- The last vertex of a `PPath` is its target. -/
private theorem verts_get_last {C : Type} {Es : List (C × C)} {u v : C} {k : ℕ}
    (p : PPath Es u v k) (h : k < p.verts.length) : p.verts[k]'h = v := by
  revert h
  induction p with
  | refl => intro h; simp [PPath.verts_refl]
  | step p _hmem _ih =>
    intro h
    have hlen := length_verts p
    have h1 : p.verts.length ≤ _ + 1 := le_of_eq hlen
    simp only [PPath.verts_step, List.getElem_append_right h1, hlen]
    simp

/-- `List.ofFn` over `Fin (n + 1)` splits off the last value. -/
private theorem ofFn_append_last {α : Type} (n : ℕ) (f : Fin (n + 1) → α) :
    List.ofFn f = List.ofFn (fun i : Fin n => f i.castSucc) ++ [f (Fin.last n)] := by
  refine List.ext_getElem ?_ ?_
  · simp [List.length_ofFn]
  · intro i h₁ h₂
    rw [List.getElem_ofFn]
    by_cases hi : i < n
    · have hi' : i < (List.ofFn (fun i : Fin n => f i.castSucc)).length := by
        rwa [List.length_ofFn]
      rw [List.getElem_append_left hi', List.getElem_ofFn hi']
      congr 1
    · have hlen : (List.ofFn f).length = n + 1 := List.length_ofFn
      have hin : i = n := by omega
      have hle : (List.ofFn (fun i : Fin n => f i.castSucc)).length ≤ i := by
        rw [List.length_ofFn]; omega
      have hlen2 : (List.ofFn (fun i : Fin n => f i.castSucc)).length = n :=
        List.length_ofFn
      have hsub : i - n = 0 := by omega
      simp only [List.getElem_append_right hle, hlen2, hsub,
        List.getElem_singleton (by omega : (0 : ℕ) < 1)]
      subst hin
      rfl

/-- Reading a fixed list entry by `List.getD` is measurable. -/
private theorem measurable_getD_apply {α : Type*} [MeasurableSpace α] (m : ℕ) (d : α) :
    Measurable fun l : List α => l.getD m d := by
  refine measurable_list_of_ofFn fun n => ?_
  by_cases h : m < n
  · have eqn : ∀ v : Fin n → α, (List.ofFn v).getD m d = v ⟨m, h⟩ := by
      intro v
      have hlen : m < (List.ofFn v).length := by rw [List.length_ofFn]; omega
      rw [getD_eq_getElem_of_lt (List.ofFn v) m d hlen]
      rw [List.getElem_ofFn]
    simp only [eqn]
    exact measurable_pi_apply _
  · have eqn : ∀ v : Fin n → α, (List.ofFn v).getD m d = d := by
      intro v
      have hlen : (List.ofFn v).length ≤ m := by rw [List.length_ofFn]; omega
      exact getD_eq_default_of_le (List.ofFn v) m d hlen
    simp only [eqn]
    exact measurable_const

/-- `polyLength` of a consed `ofFn` list is measurable in the coordinates. -/
private theorem measurable_polyLength_cons {α : Type*} [PseudoEMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α]
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {x : Ω → α} {u : Fin n → Ω → α}
    (hx : Measurable x) (hu : ∀ t, Measurable (u t)) :
    Measurable fun ω => polyLength (x ω :: List.ofFn fun t => u t ω) := by
  revert x u hx hu
  induction n with
  | zero =>
    intro x u _ _
    have h0 : ∀ ω, polyLength (x ω :: List.ofFn fun t : Fin 0 => u t ω) = 0 := by
      intro ω
      simp [List.ofFn_zero, polyLength]
    simp only [h0]
    exact measurable_const
  | succ n ih =>
    intro x u hx hu
    have hdecomp : ∀ ω, polyLength (x ω :: List.ofFn fun t : Fin (n + 1) => u t ω)
        = edist (x ω) (u 0 ω)
          + polyLength (u 0 ω :: List.ofFn fun i => u i.succ ω) := by
      intro ω
      simp only [List.ofFn_succ, polyLength]
    simp only [hdecomp]
    refine Measurable.add ?_ ?_
    · exact measurable_edist.comp (hx.prodMk (hu 0))
    · exact ih (hu 0) (fun i => hu i.succ)

/-- Equality of two measurable functions holds on a measurable set. -/
private theorem measSet_eq_of_measurable {α : Type*} [EMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α]
    {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → α} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {ω | f ω = g ω} := by
  have hed : Measurable fun ω => edist (f ω) (g ω) :=
    measurable_edist.comp (hf.prodMk hg)
  have heq : {ω | f ω = g ω} = (fun ω => edist (f ω) (g ω)) ⁻¹' {0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact (edist_eq_zero (x := f ω) (y := g ω)).symm
  rw [heq]
  exact hed (measurableSet_singleton 0)

/-- Membership of a measurable point in a random list is measurable. -/
private theorem measSet_mem_list {E : Type*} [EMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {Ω : Type*}
    [MeasurableSpace Ω] {u : Ω → E} {V : Ω → List E} (hu : Measurable u)
    (hV : Measurable V) (d : E) :
    MeasurableSet {ω | u ω ∈ V ω} := by
  have hunion : {ω | u ω ∈ V ω}
      = ⋃ m : ℕ, ({ω | (V ω).getD m d = u ω} ∩ {ω | m < (V ω).length}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hmem
      obtain ⟨m, hm, heq⟩ := List.getElem_of_mem hmem
      refine ⟨m, ?_, hm⟩
      rw [getD_eq_getElem_of_lt _ _ _ hm]
      exact heq
    · intro hex
      obtain ⟨m, heq, hm⟩ := hex
      rw [getD_eq_getElem_of_lt _ _ _ hm] at heq
      rw [← heq]
      exact List.getElem_mem hm
  rw [hunion]
  refine MeasurableSet.iUnion fun m => ?_
  refine MeasurableSet.inter ?_ ?_
  · exact measSet_eq_of_measurable ((measurable_getD_apply m d).comp hV) hu
  · exact measurableSet_lt measurable_const (measurable_list_length.comp hV)

/-- The set of outcomes where index data encodes a valid walk is measurable. -/
private theorem measSet_walk_valid {E : Type*} [EMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {Ω : Type*}
    [MeasurableSpace Ω] {V : Ω → List E} {Es : Ω → List (E × E)} (hV : Measurable V)
    (hEs : Measurable Es) (start : E) {T : Set E} (hT : MeasurableSet T) (k : ℕ)
    (L : List ℕ) :
    MeasurableSet {ω | (∀ s : Fin k, L.getD s.val 0 < (Es ω).length)
      ∧ (∀ s : Fin k, s.val = 0 →
        ((Es ω).getD (L.getD s.val 0) (start, start)).1 = start)
      ∧ (∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
        ((Es ω).getD (L.getD s₁.val 0) (start, start)).2
          = ((Es ω).getD (L.getD s₂.val 0) (start, start)).1)
      ∧ (if k = 0 then start
          else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ V ω
      ∧ (if k = 0 then start
          else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ T} := by
  have heq : {ω | (∀ s : Fin k, L.getD s.val 0 < (Es ω).length)
        ∧ (∀ s : Fin k, s.val = 0 →
          ((Es ω).getD (L.getD s.val 0) (start, start)).1 = start)
        ∧ (∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
          ((Es ω).getD (L.getD s₁.val 0) (start, start)).2
            = ((Es ω).getD (L.getD s₂.val 0) (start, start)).1)
        ∧ (if k = 0 then start
            else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ V ω
        ∧ (if k = 0 then start
            else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ T}
      = {ω | ∀ s : Fin k, L.getD s.val 0 < (Es ω).length} ∩ ({ω | ∀ s : Fin k,
          s.val = 0 → ((Es ω).getD (L.getD s.val 0) (start, start)).1 = start} ∩ ({ω |
          ∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
            ((Es ω).getD (L.getD s₁.val 0) (start, start)).2
              = ((Es ω).getD (L.getD s₂.val 0) (start, start)).1} ∩ ({ω |
          (if k = 0 then start
              else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ V ω} ∩ {ω |
          (if k = 0 then start
              else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ T}))) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  have m1 : MeasurableSet {ω | ∀ s : Fin k, L.getD s.val 0 < (Es ω).length} := by
    have heq1 : {ω | ∀ s : Fin k, L.getD s.val 0 < (Es ω).length}
        = ⋂ s : Fin k, {ω | L.getD s.val 0 < (Es ω).length} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [heq1]
    refine MeasurableSet.iInter fun s => ?_
    exact measurableSet_lt measurable_const (measurable_list_length.comp hEs)
  have m2 : MeasurableSet {ω | ∀ s : Fin k, s.val = 0 →
      ((Es ω).getD (L.getD s.val 0) (start, start)).1 = start} := by
    have heq2 : {ω | ∀ s : Fin k, s.val = 0 →
          ((Es ω).getD (L.getD s.val 0) (start, start)).1 = start}
        = ⋂ s : Fin k, (if s.val = 0 then {ω |
          ((Es ω).getD (L.getD s.val 0) (start, start)).1 = start} else Set.univ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hall s
        by_cases hs : s.val = 0
        · rw [ite_eq_left hs]
          exact hall s hs
        · rw [ite_eq_right hs]
          exact Set.mem_univ ω
      · intro hall s hs
        have h2 := hall s
        rw [ite_eq_left hs] at h2
        exact h2
    rw [heq2]
    refine MeasurableSet.iInter fun s => ?_
    by_cases hs : s.val = 0
    · rw [ite_eq_left hs]
      exact measSet_eq_of_measurable (((measurable_getD_apply _ _).comp hEs).fst)
        measurable_const
    · rw [ite_eq_right hs]
      exact MeasurableSet.univ
  have m3 : MeasurableSet {ω | ∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
      ((Es ω).getD (L.getD s₁.val 0) (start, start)).2
        = ((Es ω).getD (L.getD s₂.val 0) (start, start)).1} := by
    have heq3 : {ω | ∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
          ((Es ω).getD (L.getD s₁.val 0) (start, start)).2
            = ((Es ω).getD (L.getD s₂.val 0) (start, start)).1}
        = ⋂ s₁ : Fin k, ⋂ s₂ : Fin k, (if s₁.val + 1 = s₂.val then {ω |
          ((Es ω).getD (L.getD s₁.val 0) (start, start)).2
            = ((Es ω).getD (L.getD s₂.val 0) (start, start)).1} else Set.univ) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hall s₁ s₂
        by_cases hs : s₁.val + 1 = s₂.val
        · rw [ite_eq_left hs]
          exact hall s₁ s₂ hs
        · rw [ite_eq_right hs]
          exact Set.mem_univ ω
      · intro hall s₁ s₂ hs
        have h2 := hall s₁ s₂
        rw [ite_eq_left hs] at h2
        exact h2
    rw [heq3]
    refine MeasurableSet.iInter fun s₁ => ?_
    refine MeasurableSet.iInter fun s₂ => ?_
    by_cases hs : s₁.val + 1 = s₂.val
    · rw [ite_eq_left hs]
      exact measSet_eq_of_measurable (((measurable_getD_apply _ _).comp hEs).snd)
        (((measurable_getD_apply _ _).comp hEs).fst)
    · rw [ite_eq_right hs]
      exact MeasurableSet.univ
  have hu : Measurable fun ω => (if k = 0 then start
      else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) := by
    by_cases hk : k = 0
    · simp only [hk, ite_true]
      exact measurable_const
    · simp only [hk, ite_false]
      exact ((measurable_getD_apply _ _).comp hEs).snd
  have m4 : MeasurableSet {ω | (if k = 0 then start
      else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ V ω} :=
    measSet_mem_list hu hV start
  have m5 : MeasurableSet {ω | (if k = 0 then start
      else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ T} := hu hT
  rw [heq]
  exact m1.inter (m2.inter (m3.inter (m4.inter m5)))

/-- Valid index data determines a `PPath` with the expected vertices. -/
private theorem exists_ppath_of_walk {C : Type} (Es : List (C × C)) (start : C)
    (k : ℕ) (L : List ℕ)
    (hLen : ∀ s : Fin k, L.getD s.val 0 < Es.length)
    (hHead : ∀ s : Fin k, s.val = 0 →
      (Es.getD (L.getD s.val 0) (start, start)).1 = start)
    (hChain : ∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
      (Es.getD (L.getD s₁.val 0) (start, start)).2
        = (Es.getD (L.getD s₂.val 0) (start, start)).1) :
    ∃ p : PPath Es start (if k = 0 then start
      else (Es.getD (L.getD (k - 1) 0) (start, start)).2) k,
      p.verts = List.ofFn fun t : Fin (k + 1) => (if t.val = 0 then start
        else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2) := by
  revert hLen hHead hChain
  induction k with
  | zero =>
    intro _ _ _
    have hW0 : (if (0 : ℕ) = 0 then start
        else (Es.getD (L.getD (0 - 1) 0) (start, start)).2) = start := by simp
    have hof : (List.ofFn fun t : Fin (0 + 1) => (if t.val = 0 then start
        else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2)) = [start] := by
      simp [List.ofFn_succ, List.ofFn_zero]
    rw [hW0]
    refine ⟨PPath.refl start, ?_⟩
    rw [PPath.verts_refl, hof]
  | succ k ih =>
    intro hLen' hHead' hChain'
    have hLen : ∀ s : Fin k, L.getD s.val 0 < Es.length :=
      fun s => hLen' s.castSucc
    have hHead : ∀ s : Fin k, s.val = 0 →
        (Es.getD (L.getD s.val 0) (start, start)).1 = start := by
      intro s hs
      exact hHead' s.castSucc hs
    have hChain : ∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
        (Es.getD (L.getD s₁.val 0) (start, start)).2
          = (Es.getD (L.getD s₂.val 0) (start, start)).1 := by
      intro s₁ s₂ hs
      exact hChain' s₁.castSucc s₂.castSucc hs
    obtain ⟨p, hpverts⟩ := ih hLen hHead hChain
    have hlenK : L.getD k 0 < Es.length := hLen' ⟨k, by omega⟩
    have hne : ¬ k + 1 = 0 := by omega
    have hsub : k + 1 - 1 = k := by omega
    have hWk1 : (if k + 1 = 0 then start
        else (Es.getD (L.getD (k + 1 - 1) 0) (start, start)).2)
        = (Es.getD (L.getD k 0) (start, start)).2 := by
      rw [ite_eq_right hne, hsub]
    have hWk : (if k = 0 then start
        else (Es.getD (L.getD (k - 1) 0) (start, start)).2)
        = (Es.getD (L.getD k 0) (start, start)).1 := by
      by_cases hk : k = 0
      · simp only [hk, ite_true]
        exact (hHead' ⟨0, by omega⟩ rfl).symm
      · rw [ite_eq_right hk]
        exact hChain' (⟨k - 1, by omega⟩ : Fin (k + 1)) (⟨k, by omega⟩ : Fin (k + 1))
          (by change k - 1 + 1 = k; omega)
    have hget : Es.getD (L.getD k 0) (start, start) = Es[L.getD k 0]'hlenK :=
      getD_eq_getElem_of_lt Es (L.getD k 0) (start, start) hlenK
    have hmem : ((if k = 0 then start
        else (Es.getD (L.getD (k - 1) 0) (start, start)).2),
        (if k + 1 = 0 then start
          else (Es.getD (L.getD (k + 1 - 1) 0) (start, start)).2)) ∈ Es := by
      rw [hWk, hWk1, hget]
      exact List.getElem_mem hlenK
    have hfun : (fun t : Fin (k + 1) => (if t.val = 0 then start
        else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2))
        = fun i : Fin (k + 1) => (fun t : Fin (k + 1 + 1) => (if t.val = 0 then start
          else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2)) i.castSucc := by
      funext i
      rfl
    have hlast : (if k + 1 = 0 then start
        else (Es.getD (L.getD (k + 1 - 1) 0) (start, start)).2)
        = (fun t : Fin (k + 1 + 1) => (if t.val = 0 then start
          else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2))
          (Fin.last (k + 1)) := rfl
    have hsnoc := ofFn_append_last (k + 1) (fun t : Fin (k + 1 + 1) =>
      (if t.val = 0 then start else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2))
    refine ⟨p.step hmem, ?_⟩
    rw [PPath.verts_step, hpverts, hfun, hlast, ← hsnoc]

/-- Every `PPath` arises from walk index data with the same vertices. -/
private theorem exists_walk_idx_of_ppath {C : Type} {Es : List (C × C)} {start : C}
    {v : C} {k : ℕ} (p : PPath Es start v k) :
    ∃ L : List ℕ, (∀ s : Fin k, L.getD s.val 0 < Es.length)
      ∧ (∀ s : Fin k, s.val = 0 → (Es.getD (L.getD s.val 0) (start, start)).1 = start)
      ∧ (∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
        (Es.getD (L.getD s₁.val 0) (start, start)).2
          = (Es.getD (L.getD s₂.val 0) (start, start)).1)
      ∧ List.ofFn (fun t : Fin (k + 1) => (if t.val = 0 then start
        else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2)) = p.verts := by
  induction p with
  | refl =>
    refine ⟨[], (fun s => s.elim0), (fun s _ => s.elim0), (fun s₁ _ _ => s₁.elim0), ?_⟩
    rw [PPath.verts_refl]
    simp [List.ofFn_succ, List.ofFn_zero]
  | @step w v kk p hmem ih =>
    obtain ⟨L, hLen, hHead, hChain, hverts⟩ := ih
    obtain ⟨m, hm, heq⟩ := List.getElem_of_mem hmem
    set L' : List ℕ := List.ofFn fun t : Fin (kk + 1) =>
      (if t.val = kk then m else L.getD t.val 0) with hLdef
    have hGet : ∀ (t : ℕ) (ht : t < kk + 1),
        L'.getD t 0 = (if t = kk then m else L.getD t 0) := by
      intro t ht
      have hlen : L'.length = kk + 1 := by rw [hLdef, List.length_ofFn]
      have ht' : t < L'.length := by rw [hlen]; exact ht
      rw [hLdef, getD_eq_getElem_of_lt _ _ _ ht']
      exact List.getElem_ofFn ht'
    have hgm : Es.getD m (start, start) = (w, v) := by
      rw [getD_eq_getElem_of_lt _ _ _ hm]
      exact heq
    have hgm1 : (Es.getD m (start, start)).1 = w := by simp only [hgm]
    have hgm2 : (Es.getD m (start, start)).2 = v := by simp only [hgm]
    have hLen' : ∀ s : Fin (kk + 1), L'.getD s.val 0 < Es.length := by
      intro s
      rw [hGet s.val s.2]
      by_cases hs : s.val = kk
      · rw [ite_eq_left hs]
        exact hm
      · rw [ite_eq_right hs]
        exact hLen ⟨s.val, by omega⟩
    have hHead' : ∀ s : Fin (kk + 1), s.val = 0 →
        (Es.getD (L'.getD s.val 0) (start, start)).1 = start := by
      intro s hs0
      rw [hGet s.val s.2]
      by_cases hs : s.val = kk
      · rw [ite_eq_left hs]
        have hkk : kk = 0 := by omega
        have hwu : w = start := by
          rw [hkk] at p
          have h0 : (0 : ℕ) < p.verts.length := by rw [length_verts p]; omega
          exact (verts_get_last p h0).symm.trans (verts_get_zero p h0)
        exact hgm1.trans hwu
      · rw [ite_eq_right hs]
        exact hHead ⟨s.val, by omega⟩ hs0
    have hcorr : ∀ (t : ℕ) (ht : t < kk + 1), (if t = 0 then start
        else (Es.getD (L.getD (t - 1) 0) (start, start)).2)
        = p.verts[t]'(by rw [length_verts p]; omega) := by
      intro t ht
      have h1 : t < (List.ofFn fun s : Fin (kk + 1) => (if s.val = 0 then start
          else (Es.getD (L.getD (s.val - 1) 0) (start, start)).2)).length := by
        rw [List.length_ofFn]; omega
      have e1 := List.getElem_ofFn (f := (fun s : Fin (kk + 1) => (if s.val = 0 then start
        else (Es.getD (L.getD (s.val - 1) 0) (start, start)).2))) (i := t) h1
      have e2 : (List.ofFn fun s : Fin (kk + 1) => (if s.val = 0 then start
          else (Es.getD (L.getD (s.val - 1) 0) (start, start)).2))[t]'h1
          = p.verts[t]'(by rw [length_verts p]; omega) := by simp only [hverts]
      exact e1.symm.trans e2
    have hChain' : ∀ s₁ s₂ : Fin (kk + 1), s₁.val + 1 = s₂.val →
        (Es.getD (L'.getD s₁.val 0) (start, start)).2
          = (Es.getD (L'.getD s₂.val 0) (start, start)).1 := by
      intro s₁ s₂ hs
      rw [hGet s₁.val s₁.2, hGet s₂.val s₂.2]
      by_cases h1 : s₁.val = kk
      · have hs2 := s₂.2
        omega
      · by_cases h2 : s₂.val = kk
        · rw [ite_eq_right h1, ite_eq_left h2]
          have hs1 : s₁.val + 1 = kk := by omega
          rw [hgm1]
          have hne1 : ¬ s₁.val + 1 = 0 := by omega
          have hsub1 : s₁.val + 1 - 1 = s₁.val := by omega
          have eW : (Es.getD (L.getD s₁.val 0) (start, start)).2
              = (if s₁.val + 1 = 0 then start
                else (Es.getD (L.getD (s₁.val + 1 - 1) 0) (start, start)).2) := by
            rw [ite_eq_right hne1, hsub1]
          rw [eW, hs1]
          exact (hcorr kk (by omega)).trans
            (verts_get_last p (by rw [length_verts p]; omega))
        · rw [ite_eq_right h1, ite_eq_right h2]
          exact hChain ⟨s₁.val, by omega⟩ ⟨s₂.val, by omega⟩ hs
    have hweq : ∀ (t : ℕ) (ht : t ≤ kk), (if t = 0 then start
        else (Es.getD (L'.getD (t - 1) 0) (start, start)).2)
        = (if t = 0 then start else (Es.getD (L.getD (t - 1) 0) (start, start)).2) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        simp
      · have ht1 : t - 1 < kk + 1 := by omega
        have hne2 : ¬ t - 1 = kk := by omega
        have eL : L'.getD (t - 1) 0 = L.getD (t - 1) 0 := by
          rw [hGet (t - 1) ht1, ite_eq_right hne2]
        rw [ite_eq_right ht0, ite_eq_right ht0, eL]
    have hWlast : (if kk + 1 = 0 then start
        else (Es.getD (L'.getD (kk + 1 - 1) 0) (start, start)).2) = v := by
      have h1 : L'.getD kk 0 = m := by
        rw [hGet kk (by omega), ite_eq_left rfl]
      have h2 : kk + 1 - 1 = kk := by omega
      have hne3 : ¬ kk + 1 = 0 := by omega
      rw [ite_eq_right hne3, h2, h1, hgm2]
    have hofeq : (List.ofFn fun i : Fin (kk + 1) => (fun t : Fin (kk + 1 + 1) =>
          (if t.val = 0 then start else (Es.getD (L'.getD (t.val - 1) 0) (start, start)).2))
          i.castSucc)
        = List.ofFn (fun t : Fin (kk + 1) => (if t.val = 0 then start
          else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2)) := by
      congr 1
      funext i
      exact hweq _ (by change i.val ≤ kk; have h := i.2; omega)
    have hsnoc := ofFn_append_last (kk + 1) (fun t : Fin (kk + 1 + 1) =>
      (if t.val = 0 then start else (Es.getD (L'.getD (t.val - 1) 0) (start, start)).2))
    refine ⟨L', hLen', hHead', hChain', ?_⟩
    rw [PPath.verts_step, ← hverts, hsnoc, hofeq]
    congr 1
    congr 1

/-- Every `PPath` arises from index data attaining the walk conditions. -/
private theorem exists_idx_of_ppath {C : Type} {Es : List (C × C)} {start : C}
    {V : List C} {T : Set C} {v : C} {k : ℕ} (p : PPath Es start v k)
    (hvV : v ∈ V) (hvT : v ∈ T) :
    ∃ L : List ℕ, (∀ s : Fin k, L.getD s.val 0 < Es.length)
      ∧ (∀ s : Fin k, s.val = 0 → (Es.getD (L.getD s.val 0) (start, start)).1 = start)
      ∧ (∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
        (Es.getD (L.getD s₁.val 0) (start, start)).2
          = (Es.getD (L.getD s₂.val 0) (start, start)).1)
      ∧ (if k = 0 then start else (Es.getD (L.getD (k - 1) 0) (start, start)).2) ∈ V
      ∧ (if k = 0 then start else (Es.getD (L.getD (k - 1) 0) (start, start)).2) ∈ T
      ∧ List.ofFn (fun t : Fin (k + 1) => (if t.val = 0 then start
        else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2)) = p.verts := by
  obtain ⟨L, hLen, hHead, hChain, hverts⟩ := exists_walk_idx_of_ppath p
  have hWk : (if k = 0 then start else (Es.getD (L.getD (k - 1) 0) (start, start)).2)
      = v := by
    have e1 : (List.ofFn fun t : Fin (k + 1) => (if t.val = 0 then start
        else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2))[k]'(by
        rw [List.length_ofFn]; omega)
        = p.verts[k]'(by rw [length_verts p]; omega) := by simp only [hverts]
    have e2 := List.getElem_ofFn (f := (fun t : Fin (k + 1) => (if t.val = 0 then start
      else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2))) (i := k)
      (by rw [List.length_ofFn]; omega)
    have e3 := verts_get_last p (by rw [length_verts p]; omega)
    exact e2.symm.trans (e1.trans e3)
  refine ⟨L, hLen, hHead, hChain, ?_, ?_, hverts⟩
  · rw [hWk]
    exact hvV
  · rw [hWk]
    exact hvT

/-- The length cost is a countable infimum over walk index data. -/
private theorem graphBestCost_eq_iInf {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (V : List E) (Es : List (E × E)) (start : E) (T : Set E) :
    graphBestCost (fun σ => pathLength σ) V Es start T
      = ⨅ (k : ℕ) (L : List ℕ), ⨅ _ : ((∀ s : Fin k, L.getD s.val 0 < Es.length)
        ∧ (∀ s : Fin k, s.val = 0 → (Es.getD (L.getD s.val 0) (start, start)).1 = start)
        ∧ (∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
          (Es.getD (L.getD s₁.val 0) (start, start)).2
            = (Es.getD (L.getD s₂.val 0) (start, start)).1)
        ∧ (if k = 0 then start else (Es.getD (L.getD (k - 1) 0) (start, start)).2) ∈ V
        ∧ (if k = 0 then start else (Es.getD (L.getD (k - 1) 0) (start, start)).2) ∈ T),
        polyLength (List.ofFn fun t : Fin (k + 1) => (if t.val = 0 then start
          else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2)) := by
  refine le_antisymm ?_ ?_
  · simp only [graphBestCost]
    refine le_iInf fun k => le_iInf fun L => ?_
    by_cases hValid : (∀ s : Fin k, L.getD s.val 0 < Es.length)
        ∧ (∀ s : Fin k, s.val = 0 → (Es.getD (L.getD s.val 0) (start, start)).1 = start)
        ∧ (∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
          (Es.getD (L.getD s₁.val 0) (start, start)).2
            = (Es.getD (L.getD s₂.val 0) (start, start)).1)
        ∧ (if k = 0 then start else (Es.getD (L.getD (k - 1) 0) (start, start)).2) ∈ V
        ∧ (if k = 0 then start else (Es.getD (L.getD (k - 1) 0) (start, start)).2) ∈ T
    · obtain ⟨hLen, hHead, hChain, hEndV, hEndT⟩ := hValid
      obtain ⟨p, hpverts⟩ := exists_ppath_of_walk Es start k L hLen hHead hChain
      have hbr : (⨅ _ : ((∀ s : Fin k, L.getD s.val 0 < Es.length)
          ∧ (∀ s : Fin k, s.val = 0 →
            (Es.getD (L.getD s.val 0) (start, start)).1 = start)
          ∧ (∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
            (Es.getD (L.getD s₁.val 0) (start, start)).2
              = (Es.getD (L.getD s₂.val 0) (start, start)).1)
          ∧ (if k = 0 then start else (Es.getD (L.getD (k - 1) 0) (start, start)).2) ∈ V
          ∧ (if k = 0 then start else (Es.getD (L.getD (k - 1) 0) (start, start)).2) ∈ T),
          polyLength (List.ofFn fun t : Fin (k + 1) => (if t.val = 0 then start
            else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2)))
          = polyLength (List.ofFn fun t : Fin (k + 1) => (if t.val = 0 then start
            else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2)) :=
        @iInf_const _ _ _ _ _ ⟨hLen, hHead, hChain, hEndV, hEndT⟩
      rw [hbr]
      have heq : pathLength p.realize
          = polyLength (List.ofFn fun t : Fin (k + 1) => (if t.val = 0 then start
            else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2)) := by
        simp only [PPath.pathLength_realize, hpverts]
      exact iInf_le_of_le _ (iInf_le_of_le hEndV (iInf_le_of_le hEndT
        (iInf_le_of_le k (iInf_le_of_le p (le_of_eq heq)))))
    · have htop : (⨅ _ : ((∀ s : Fin k, L.getD s.val 0 < Es.length)
          ∧ (∀ s : Fin k, s.val = 0 →
            (Es.getD (L.getD s.val 0) (start, start)).1 = start)
          ∧ (∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
            (Es.getD (L.getD s₁.val 0) (start, start)).2
              = (Es.getD (L.getD s₂.val 0) (start, start)).1)
          ∧ (if k = 0 then start else (Es.getD (L.getD (k - 1) 0) (start, start)).2) ∈ V
          ∧ (if k = 0 then start else (Es.getD (L.getD (k - 1) 0) (start, start)).2) ∈ T),
          polyLength (List.ofFn fun t : Fin (k + 1) => (if t.val = 0 then start
            else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2))) = ⊤ :=
        le_antisymm le_top (le_iInf fun h => absurd h hValid)
      rw [htop]
      exact le_top
  · simp only [graphBestCost]
    refine le_iInf fun v => le_iInf fun hvV => le_iInf fun hvT => le_iInf fun k =>
      le_iInf fun p => ?_
    rw [PPath.pathLength_realize]
    obtain ⟨L, hLen, hHead, hChain, hEndV, hEndT, hverts⟩ :=
      exists_idx_of_ppath p hvV hvT
    have h1 : (⨅ _ : ((∀ s : Fin k, L.getD s.val 0 < Es.length)
        ∧ (∀ s : Fin k, s.val = 0 →
          (Es.getD (L.getD s.val 0) (start, start)).1 = start)
        ∧ (∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
          (Es.getD (L.getD s₁.val 0) (start, start)).2
            = (Es.getD (L.getD s₂.val 0) (start, start)).1)
        ∧ (if k = 0 then start else (Es.getD (L.getD (k - 1) 0) (start, start)).2) ∈ V
        ∧ (if k = 0 then start else (Es.getD (L.getD (k - 1) 0) (start, start)).2) ∈ T),
        polyLength (List.ofFn fun t : Fin (k + 1) => (if t.val = 0 then start
          else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2)))
        = polyLength p.verts := by
      have hbr : (⨅ _ : ((∀ s : Fin k, L.getD s.val 0 < Es.length)
          ∧ (∀ s : Fin k, s.val = 0 →
            (Es.getD (L.getD s.val 0) (start, start)).1 = start)
          ∧ (∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
            (Es.getD (L.getD s₁.val 0) (start, start)).2
              = (Es.getD (L.getD s₂.val 0) (start, start)).1)
          ∧ (if k = 0 then start else (Es.getD (L.getD (k - 1) 0) (start, start)).2) ∈ V
          ∧ (if k = 0 then start else (Es.getD (L.getD (k - 1) 0) (start, start)).2) ∈ T),
          polyLength (List.ofFn fun t : Fin (k + 1) => (if t.val = 0 then start
            else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2)))
          = polyLength (List.ofFn fun t : Fin (k + 1) => (if t.val = 0 then start
            else (Es.getD (L.getD (t.val - 1) 0) (start, start)).2)) :=
        @iInf_const _ _ _ _ _ ⟨hLen, hHead, hChain, hEndV, hEndT⟩
      rw [hbr, hverts]
    exact iInf_le_of_le k (iInf_le_of_le L (le_of_eq h1))

/-- The shared measurability result, in a Borel second-countable
standard-Borel space: the geometric length cost of measurable random
vertex and edge lists is measurable for every measurable terminal set. -/
theorem measurable_graphBestCost_pathLength {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [StandardBorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {V : Ω → List E}
    {Es : Ω → List (E × E)} (hV : Measurable V) (hEs : Measurable Es) (start : E) {T : Set E}
    (hT : MeasurableSet T) :
    Measurable fun ω => graphBestCost (fun σ => pathLength σ) (V ω) (Es ω) start T := by
  classical
  simp only [graphBestCost_eq_iInf]
  refine Measurable.iInf fun k => Measurable.iInf fun L => ?_
  have hset : MeasurableSet {ω | (∀ s : Fin k, L.getD s.val 0 < (Es ω).length)
      ∧ (∀ s : Fin k, s.val = 0 →
        ((Es ω).getD (L.getD s.val 0) (start, start)).1 = start)
      ∧ (∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
        ((Es ω).getD (L.getD s₁.val 0) (start, start)).2
          = ((Es ω).getD (L.getD s₂.val 0) (start, start)).1)
      ∧ (if k = 0 then start
          else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ V ω
      ∧ (if k = 0 then start
          else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ T} :=
    measSet_walk_valid hV hEs start hT k L
  have hcoord : ∀ t : Fin (k + 1), Measurable fun ω => (if t.val = 0 then start
      else ((Es ω).getD (L.getD (t.val - 1) 0) (start, start)).2) := by
    intro t
    by_cases ht : t.val = 0
    · simp only [ite_eq_left ht]
      exact measurable_const
    · simp only [ite_eq_right ht]
      exact ((measurable_getD_apply _ _).comp hEs).snd
  have hcost : Measurable fun ω => polyLength (List.ofFn fun t : Fin (k + 1) =>
      (if t.val = 0 then start else ((Es ω).getD (L.getD (t.val - 1) 0) (start, start)).2)) := by
    simp only [List.ofFn_succ]
    exact measurable_polyLength_cons (hcoord 0) (fun i => hcoord i.succ)
  have heq : (fun ω => ⨅ _ : ((∀ s : Fin k, L.getD s.val 0 < (Es ω).length)
        ∧ (∀ s : Fin k, s.val = 0 →
          ((Es ω).getD (L.getD s.val 0) (start, start)).1 = start)
        ∧ (∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
          ((Es ω).getD (L.getD s₁.val 0) (start, start)).2
            = ((Es ω).getD (L.getD s₂.val 0) (start, start)).1)
        ∧ (if k = 0 then start
            else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ V ω
        ∧ (if k = 0 then start
            else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ T),
        polyLength (List.ofFn fun t : Fin (k + 1) => (if t.val = 0 then start
          else ((Es ω).getD (L.getD (t.val - 1) 0) (start, start)).2)))
      = fun ω => if (∀ s : Fin k, L.getD s.val 0 < (Es ω).length)
        ∧ (∀ s : Fin k, s.val = 0 →
          ((Es ω).getD (L.getD s.val 0) (start, start)).1 = start)
        ∧ (∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
          ((Es ω).getD (L.getD s₁.val 0) (start, start)).2
            = ((Es ω).getD (L.getD s₂.val 0) (start, start)).1)
        ∧ (if k = 0 then start
            else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ V ω
        ∧ (if k = 0 then start
            else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ T
        then polyLength (List.ofFn fun t : Fin (k + 1) => (if t.val = 0 then start
          else ((Es ω).getD (L.getD (t.val - 1) 0) (start, start)).2)) else ⊤ := by
    funext ω
    by_cases h : (∀ s : Fin k, L.getD s.val 0 < (Es ω).length)
        ∧ (∀ s : Fin k, s.val = 0 →
          ((Es ω).getD (L.getD s.val 0) (start, start)).1 = start)
        ∧ (∀ s₁ s₂ : Fin k, s₁.val + 1 = s₂.val →
          ((Es ω).getD (L.getD s₁.val 0) (start, start)).2
            = ((Es ω).getD (L.getD s₂.val 0) (start, start)).1)
        ∧ (if k = 0 then start
            else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ V ω
        ∧ (if k = 0 then start
            else ((Es ω).getD (L.getD (k - 1) 0) (start, start)).2) ∈ T
    · rw [ite_eq_left h]
      exact @iInf_const _ _ _ _ _ ⟨h⟩
    · rw [ite_eq_right h]
      exact le_antisymm le_top (le_iInf fun h' => absurd h' h)
  rw [heq]
  exact Measurable.ite hset hcost measurable_const

/-- With measurable oracles, the sPRM length process is measurable for
every measurable terminal set. -/
theorem measurable_sprmBestCost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    [DecidableEq E] {O : Oracles E} (hO : OraclesMeasurable O) (start : E) {T : Set E}
    (hT : MeasurableSet T) (N : ℕ) : Measurable (sprmBestCost O start T N) := by
  unfold sprmBestCost
  refine measurable_graphBestCost_pathLength ?_ ?_ start hT
  · exact (measurable_sprmVertices hO start).comp (measurable_rawPrefix N)
  · exact (measurable_sprmEdges hO start).comp (measurable_rawPrefix N)

/-- With measurable oracles, the PRM* length process is measurable for
every measurable terminal set. -/
theorem measurable_prmStarBestCost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    [DecidableEq E] {O : Oracles E} (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) (start : E)
    {T : Set E} (hT : MeasurableSet T) (N : ℕ) :
    Measurable (prmStarBestCost O radiusOf start T N) := by
  unfold prmStarBestCost
  refine measurable_graphBestCost_pathLength ?_ ?_ start hT
  · exact (measurable_prmStarVertices hO start).comp (measurable_rawPrefix N)
  · exact (measurable_prmStarEdges hO radiusOf start).comp (measurable_rawPrefix N)

/-- With measurable oracles, the RRT length process is measurable for
every measurable terminal set. -/
theorem measurable_rrtBestCost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    [DecidableEq E] {O : Oracles E} (hO : OraclesMeasurable O) (start : E) {T : Set E}
    (hT : MeasurableSet T) (N : ℕ) : Measurable (rrtBestCost O start T N) := by
  unfold rrtBestCost
  refine measurable_graphBestCost_pathLength ?_ ?_ start hT
  · exact ((measurable_rrt hO start).comp (measurable_rawPrefix N)).fst
  · exact ((measurable_rrt hO start).comp (measurable_rawPrefix N)).snd

/-- With measurable oracles, the RRT* length process is measurable for
every measurable terminal set. -/
theorem measurable_rrtStarBestCost {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    [DecidableEq E] {O : Oracles E} (hO : OraclesMeasurable O) (radiusOf : ℕ → ℚ) (start : E)
    {T : Set E} (hT : MeasurableSet T) (N : ℕ) :
    Measurable (rrtStarBestCost O radiusOf start T N) := by
  unfold rrtStarBestCost
  refine measurable_graphBestCost_pathLength ?_ ?_ start hT
  · exact ((measurable_rrtStar hO radiusOf start).comp (measurable_rawPrefix N)).fst
  · exact (((measurable_rrtStar hO radiusOf start).comp
      (measurable_rawPrefix N)).snd).fst

/-- With measurable oracles, the sPRM length process into the closure
of the goal is measurable; the goal itself need not be measurable. -/
theorem measurable_sprmBestCost_closure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    [DecidableEq E] {O : Oracles E} (hO : OraclesMeasurable O) (start : E) (goal : Set E)
    (N : ℕ) : Measurable (sprmBestCost O start (closure goal) N) := by
  exact measurable_sprmBestCost hO start isClosed_closure.measurableSet N

/-- With measurable oracles, the PRM* length process into the closure
of the goal is measurable; the goal itself need not be measurable. -/
theorem measurable_prmStarBestCost_closure {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [StandardBorelSpace E] [DecidableEq E] {O : Oracles E} (hO : OraclesMeasurable O)
    (radiusOf : ℕ → ℚ) (start : E) (goal : Set E) (N : ℕ) :
    Measurable (prmStarBestCost O radiusOf start (closure goal) N) := by
  exact measurable_prmStarBestCost hO radiusOf start isClosed_closure.measurableSet N

/-- With measurable oracles, the RRT length process into the closure
of the goal is measurable; the goal itself need not be measurable. -/
theorem measurable_rrtBestCost_closure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    [DecidableEq E] {O : Oracles E} (hO : OraclesMeasurable O) (start : E) (goal : Set E)
    (N : ℕ) : Measurable (rrtBestCost O start (closure goal) N) := by
  exact measurable_rrtBestCost hO start isClosed_closure.measurableSet N

/-- With measurable oracles, the RRT* length process into the closure
of the goal is measurable; the goal itself need not be measurable. -/
theorem measurable_rrtStarBestCost_closure {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [StandardBorelSpace E] [DecidableEq E] {O : Oracles E} (hO : OraclesMeasurable O)
    (radiusOf : ℕ → ℚ) (start : E) (goal : Set E) (N : ℕ) :
    Measurable (rrtStarBestCost O radiusOf start (closure goal) N) := by
  exact measurable_rrtStarBestCost hO radiusOf start isClosed_closure.measurableSet N

/-! ## Asymptotic optimality -/

/-- The almost-everywhere limsup kernel of KF Definition 24: `μ` is a probability measure,
the optimum `cstar` is finite, and outside an outer-null set the limsup of the costs is
`cstar`. No measurability of the costs is assumed. -/
def AlmostSurelyOptimal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ℕ → Ω → ℝ≥0∞) (cstar : ℝ≥0∞) : Prop :=
  IsProbabilityMeasure μ ∧ cstar < ⊤ ∧ ∀ᵐ ω ∂μ, limsup (fun N => Y N ω) atTop = cstar

/-- Under the lower bound `cstar ≤ Y N ω`, the limsup kernel is the
three conjuncts on the right: `μ` a probability measure, a finite
optimum, and almost-sure convergence. -/
theorem almostSurelyOptimal_iff_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ≥0∞} {cstar : ℝ≥0∞} (hlb : ∀ N ω, cstar ≤ Y N ω) :
    AlmostSurelyOptimal μ Y cstar ↔
      IsProbabilityMeasure μ ∧ cstar < ⊤ ∧ ∀ᵐ ω ∂μ, Tendsto (fun N => Y N ω) atTop (𝓝 cstar) := by
  unfold AlmostSurelyOptimal
  constructor
  · intro h
    obtain ⟨hμ, hc, hae⟩ := h
    refine ⟨hμ, hc, hae.mono fun ω hω => ?_⟩
    have hinf : cstar ≤ liminf (fun N => Y N ω) atTop :=
      le_liminf_of_le isCobounded_ge_of_top (Eventually.of_forall fun N => hlb N ω)
    exact tendsto_of_le_liminf_of_limsup_le hinf (le_of_eq hω) isBounded_le_of_top
      isBounded_ge_of_bot
  · intro h
    obtain ⟨hμ, hc, hae⟩ := h
    exact ⟨hμ, hc, hae.mono fun ω hω => hω.limsup_eq⟩

/-- For measurable costs, the limsup event is measurable. -/
theorem measurableSet_limsup_eq {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ≥0∞}
    (hY : ∀ N, Measurable (Y N)) (cstar : ℝ≥0∞) :
    MeasurableSet {ω | limsup (fun N => Y N ω) atTop = cstar} := by
  have hmeas : Measurable fun ω => limsup (fun N => Y N ω) atTop := Measurable.limsup hY
  exact measurableSet_eq_fun hmeas measurable_const

/-- The measurable-event bridge to KF's printed form: for a probability
law `μ`, a finite optimum `cstar < ⊤`, and measurable costs, the
limsup kernel is the statement that the limsup event has probability
one. -/
theorem almostSurelyOptimal_iff_measure_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ≥0∞} {cstar : ℝ≥0∞}
    (hc : cstar < ⊤) (hY : ∀ N, Measurable (Y N)) :
    AlmostSurelyOptimal μ Y cstar ↔ μ {ω | limsup (fun N => Y N ω) atTop = cstar} = 1 := by
  unfold AlmostSurelyOptimal
  have hmeas : MeasurableSet {ω | limsup (fun N => Y N ω) atTop = cstar} :=
    measurableSet_limsup_eq hY cstar
  constructor
  · intro h
    obtain ⟨-, -, hae⟩ := h
    rw [← prob_compl_eq_zero_iff hmeas, Set.compl_ofPred]
    exact ae_iff.mp hae
  · intro h
    refine ⟨inferInstance, hc, ae_iff.mpr ?_⟩
    rw [← Set.compl_ofPred]
    exact (prob_compl_eq_zero_iff hmeas).mpr h

/-- Squeeze transfer: the kernel passes to any process between the optimum and a process
that satisfies it, such as the closure-of-goal view below the goal view. -/
theorem AlmostSurelyOptimal.of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y Y' : ℕ → Ω → ℝ≥0∞} {cstar : ℝ≥0∞} (h : AlmostSurelyOptimal μ Y cstar)
    (hlb : ∀ N ω, cstar ≤ Y' N ω) (hle : ∀ N ω, Y' N ω ≤ Y N ω) :
    AlmostSurelyOptimal μ Y' cstar := by
  unfold AlmostSurelyOptimal at h ⊢
  obtain ⟨hμ, hc, hae⟩ := h
  refine ⟨hμ, hc, hae.mono fun ω hω => ?_⟩
  have hle' : limsup (fun N => Y' N ω) atTop ≤ limsup (fun N => Y N ω) atTop :=
    limsup_le_limsup (Eventually.of_forall fun N => hle N ω) isCobounded_le_of_bot
      isBounded_le_of_top
  have hge : cstar ≤ liminf (fun N => Y' N ω) atTop :=
    le_liminf_of_le isCobounded_ge_of_top (Eventually.of_forall fun N => hlb N ω)
  have hle2 : liminf (fun N => Y' N ω) atTop ≤ limsup (fun N => Y' N ω) atTop :=
    liminf_le_limsup isBounded_le_of_top isBounded_ge_of_bot
  rw [hω] at hle'
  exact le_antisymm hle' (hge.trans hle2)

/-- KF Definition 24 for a planner graph on the box domain, with i.i.d. samples from the
free-set law read through the raw prefix of size `N`. The planner output may depend on
the cost being optimized, as in the source (parent selection and rewiring compare
costs); a cost-independent planner ignores that argument. For every source problem,
every KF cost and every robustly optimal path (selected root-BV, endpoint-fixed
reading), the
graph-walk cost into the goal satisfies the almost-everywhere limsup kernel with the
optimum's cost. The graph cost uses the goal-vertex view, terminal set `P.goal`: a selected
view, stronger than the closure view `closure P.goal` of KF's feasible paths. The closure view
is at most it (`graphBestCost_anti`), so with the geometric lower bound
(`RegionProblem.IsRobustlyOptimal.cost_le_graphBestCost`, whose edge premise the
`*_segment_subset` lemmas give under `Oracles.LinkSound`) it inherits the kernel by
`AlmostSurelyOptimal.of_le`, while a negative result for the goal view does not transfer.
Exact-minimum and probability-one readings need `GraphSourceAgreement` and
`almostSurelyOptimal_iff_measure_eq_one`. -/
def KFAsymptoticallyOptimal {d : ℕ} (B : SourceBox d)
    (output : (P : RegionProblem (EuclideanSpace ℝ (Fin d))) → KFCost P.free →
      List (EuclideanSpace ℝ (Fin d)) → PlannerGraph (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ (P : RegionProblem (EuclideanSpace ℝ (Fin d))) (hP : B.IsKFProblem P) (c : KFCost P.free)
    (y : EuclideanSpace ℝ (Fin d)) (σ : Path P.init y), P.IsRobustlyOptimal c σ →
      AlmostSurelyOptimal (@streamLaw _ _ P.freeLaw (B.isProbabilityMeasure_freeLaw hP))
        (fun N ω => graphBestCost (fun γ => (c.cost γ : ℝ≥0∞)) (output P c (rawPrefix N ω)).1
          (output P c (rawPrefix N ω)).2 P.init P.goal) (c.cost σ)

/-- The fixed-`ε` event-limit form of Solovey et al.'s Theorem 1 for a point-goal problem:
`μ` is a probability measure, `0 < ε < 1`, the robust optimum is finite, and the
probability that the cost is at most `(1 + ε)` times the robust optimum tends to `1`.
It is stated for one `ε`, before the source tunes its radius coefficient to that `ε`; it is
not almost-sure convergence. For a nonmeasurable `Y N` the measure is outer
measure; a source instantiation supplies measurability. -/
def SoloveyOptimalInProb {E : Type*} [MetricSpace E] {Ω : Type*} [MeasurableSpace Ω]
    (P : PathProblem E) (μ : Measure Ω) (Y : ℕ → Ω → ℝ≥0∞) (ε : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ 0 < ε ∧ ε < 1 ∧ P.robustOptimum < ⊤ ∧
    Tendsto (fun N => μ {ω | Y N ω ≤ ENNReal.ofReal (1 + ε) * P.robustOptimum}) atTop (𝓝 1)

end Cslib.Planning.MotionPlanning.SamplingPlanners
