/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.QuaternionCubeChamber
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Tactic

/-! # Cells of the quarter-turn cube -/
public noncomputable section
open Function Set Topology Metric
namespace QuaternionScrew
namespace Cells
private abbrev Ptn :=
  Fin 3 → Fin 3

-- State 0 is the lower face, state 1 is a free coordinate and state 2 is the upper face.
private def slot (r : ℝ) : Fin 3 :=
  if r = -1 then 0 else if r = 1 then 2 else 1

private def mark (u : Cube) : Ptn := fun i ↦ slot (u i).val

private def reflect (i : Fin 3) : Fin 3 :=
  ![2, 1, 0] i

private def rot (j : Fin 3) (v : Ptn) : Ptn :=
  ![![reflect (v 0), reflect (v 2), v 1], ![v 2, reflect (v 1), reflect (v 0)],
      ![reflect (v 1), v 0, reflect (v 2)]]
    j

private lemma low (s : ℝ) : slot s = 0 ↔ s = -1 := by unfold slot; split_ifs <;> simp_all

private lemma high (s : ℝ) : slot s = 2 ↔ s = 1 := by
  unfold slot
  split_ifs <;> simp_all; norm_num

private lemma middle (s : Side) : slot s.val = 1 ↔ |s.val| < 1 := by
  rw [abs_lt]; unfold slot; split_ifs with lo hi
  · rw [lo]; norm_num
  · rw [hi]; norm_num
  · exact
      iff_of_true rfl
        ⟨lt_of_le_of_ne s.property.1 (Ne.symm lo), lt_of_le_of_ne s.property.2 hi⟩

private lemma sign_slot (r : ℝ) : slot (-r) = reflect (slot r) := by
  by_cases l : r = -1
  · subst r; norm_num [slot, reflect]
  by_cases h : r = 1
  · subst r; norm_num [slot, reflect]
  · have h₁ : -r ≠ -1 := fun e ↦ h (by linarith)
    have h₂ : -r ≠ 1 := fun e ↦ l (by linarith); simp [slot, h, l, h₁, h₂, reflect]

private lemma mark_turn (j : Fin 3) (u : Cube) : mark (turn j u) = rot j (mark u) := by
  funext k; change slot (turn j u k).val = _; rw [turn_coordinates]
  fin_cases j <;> fin_cases k <;>
    first
    | exact sign_slot _
    | rfl

private def dim (p : Ptn) : ℕ :=
  Fintype.card { j : Fin 3 // p j = 1 }

-- One representative of every orbit of open cubical faces, ordered by dimension.
private def code : Fin 10 → Ptn :=
  ![![0, 0, 0], ![0, 0, 2], ![0, 0, 1], ![0, 1, 0], ![0, 1, 2], ![0, 2, 1], ![0, 1, 1],
    ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]

private def Related (p q : Ptn) : Prop :=
  p = q ∨ (∃ i : Fin 3, p i = 0 ∧ q = rot i p) ∨ (∃ i : Fin 3, q i = 0 ∧ p = rot i q)

private instance decRelated (p q : Ptn) : Decidable (Related p q) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private lemma invariant : ∀ p q : Ptn, Related p q → dim p = dim q := by decide

private lemma reps : ∀ p : Ptn, ∃ c : Fin 10, Related p (code c) := by decide

private lemma unique_code : ∀ a b : Fin 10, Related (code a) (code b) → a = b := by
  decide

private lemma no_folds :
    ∀ a b : Fin 10, ∀ i : Fin 3, code a i = 0 → code b ≠ rot i (code a) := by decide

private lemma rot_inv : ∀ i : Fin 3, ∀ p : Ptn, rot i (rot i (rot i (rot i p))) = p := by
  decide

private lemma from_eq {u v : Cube} (e : point u = point v) : Related (mark u) (mark v) := by
  rcases (point_rel ..).mp e with rfl | ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨i, (low _).mpr h, mark_turn ..⟩)
  · exact .inr (.inr ⟨i, (low _).mpr h, mark_turn ..⟩)

private lemma canonical_eq {c d : Fin 10} {u v : Cube} (a : mark u = code c)
    (b : mark v = code d) (e : point u = point v) : c = d ∧ u = v := by
  refine ⟨unique_code c d (by rw [← a, ← b]; exact from_eq e), ?_⟩
  rcases (point_rel ..).mp e with rfl | ⟨i, h, rfl⟩ | ⟨i, h, rfl⟩
  · rfl
  · exact
      (no_folds c d i (by rw [← a]; exact (low _).mpr h)
          (b.symm.trans ((mark_turn ..).trans (congrArg (rot i) a)))).elim
  · exact
      (no_folds d c i (by rw [← b]; exact (low _).mpr h)
          (a.symm.trans ((mark_turn ..).trans (congrArg (rot i) b)))).elim

private lemma rep_point (u : Cube) :
    ∃ c : Fin 10, ∃ v : Cube, mark v = code c ∧ point v = point u := by
  obtain ⟨c, h⟩ := reps (mark u); refine ⟨c, ?_⟩
  rcases h with e | ⟨i, lo, eq⟩ | ⟨i, lo, eq⟩
  · exact ⟨u, e, rfl⟩
  · exact
      ⟨turn i u, (mark_turn ..).trans eq.symm,
        ((point_rel ..).mpr (.inr (.inl ⟨i, (low _).mp lo, rfl⟩))).symm⟩
  · let v := turn i (turn i (turn i u))
    have mv : mark v = code c := by
      change mark (turn i (turn i (turn i u))) = _
      rw [mark_turn, mark_turn, mark_turn, eq, rot_inv]
    have lv : (v i).val = -1 := (low _).mp (show mark v i = 0 by rw [mv]; exact lo)
    exact ⟨v, mv, (point_rel ..).mpr (.inr (.inl ⟨i, lv, (turn_four ..).symm⟩))⟩

private def refines (p q : Ptn) : Prop :=
  ∀ j : Fin 3, p j ≠ 1 → q j = p j

private instance decRefines (p q : Ptn) : Decidable (refines p q) :=
  inferInstanceAs (Decidable (∀ j : Fin 3, p j ≠ 1 → q j = p j))

private lemma drop : ∀ p q : Ptn, refines p q → q ≠ p → dim q < dim p := by decide

/-- Labels of the $n$-cells of `decomposition`: the representative face patterns of dimension $n$
among the ten classes of open faces of the cube. -/
def Index (n : ℕ) :=
  { c : Fin 10 // dim (code c) = n }

private def indexing {n : ℕ} (c : Index n) :=
  Fintype.equivFinOfCardEq c.property

private def clamp (x : ℝ) : Side :=
  ⟨max (-1) (min 1 x), le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

private lemma clamp_val {x : ℝ} (h : |x| ≤ 1) : (clamp x).val = x := by
  obtain ⟨l, u⟩ := abs_le.mp h; change max _ (min _ _) = _
  rw [min_eq_right u, max_eq_right l]

private lemma clampC : Continuous clamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private def fill {n : ℕ} (c : Index n) (x : Fin n → ℝ) : Cube := fun j ↦
  if h : code c.val j = 1 then clamp (x (indexing c ⟨j, h⟩))
  else
    if code c.val j = 0 then ⟨-1, by norm_num, by norm_num⟩
    else ⟨1, by norm_num, by norm_num⟩

private lemma fillC {n : ℕ} (c : Index n) : Continuous (fill c) := by
  apply continuous_pi; intro j; unfold fill
  split_ifs <;>
    first
    | exact clampC.comp (continuous_apply _)
    | exact continuous_const

private lemma refines_fill {n : ℕ} (c : Index n) (x : Fin n → ℝ) :
    refines (code c.val) (mark (fill c x)) := by
  intro j h; change slot ((fill c x) j).val = _; rw [fill, dite_eq_right h]
  by_cases k : code c.val j = 0
  · rw [ite_eq_left k, k]; exact (low _).mpr rfl
  · have val : code c.val j = 2 := by have h₁ := (code c.val j).isLt; omega
    rw [ite_eq_right k, val]; exact (high _).mpr rfl

private def probe {n : ℕ} (c : Index n) (u : Cube) : Fin n → ℝ := fun i ↦
  (u ((indexing c).symm i).val).val

private lemma ball_cond {n : ℕ} (x : Fin n → ℝ) : x ∈ ball 0 1 ↔ ∀ i, |x i| < 1 := by
  rw [mem_ball, dist_zero_right]; exact pi_norm_lt_iff (by norm_num)

private lemma closed_cond {n : ℕ} (x : Fin n → ℝ) :
    x ∈ closedBall 0 1 ↔ ∀ i, |x i| ≤ 1 := by
  rw [mem_closedBall, dist_zero_right]
  exact pi_norm_le_iff_of_nonneg (by norm_num)

private lemma read_fill {n : ℕ} (c : Index n) {x : Fin n → ℝ} (h : x ∈ closedBall 0 1) :
    probe c (fill c x) = x := by
  funext i; let j := { k : Fin 3 // code c.val k = 1 }
  let u : j := (indexing c).symm i; change (fill c x u.val).val = _
  rw [fill, dite_eq_left u.property]
  change (clamp (x (indexing c ((indexing c).symm i)))).val = _
  rw [(indexing c).apply_symm_apply]; exact clamp_val ((closed_cond _).mp h i)

private lemma fill_open_iff {n : ℕ} (c : Index n) {x : Fin n → ℝ}
    (h : x ∈ closedBall 0 1) : mark (fill c x) = code c.val ↔ x ∈ ball 0 1 := by
  constructor
  · intro e; apply (ball_cond _).mpr; intro i; rw [← congrFun (read_fill c h) i]
    apply (middle _).mp; change mark (fill c x) _ = 1; rw [e]
    exact ((indexing c).symm i).property
  · intro e; funext j; by_cases l : code c.val j = 1
    · rw [l]; change slot ((fill c x) j).val = 1; apply (middle _).mpr
      rw [fill, dite_eq_left l, clamp_val ((closed_cond _).mp h _)]
      exact (ball_cond _).mp e _
    · exact refines_fill c x j l

private lemma recover {n : ℕ} (c : Index n) (u : Cube) (m : mark u = code c.val) :
    fill c (probe c u) = u := by
  funext j; apply Subtype.ext; rw [fill]; split_ifs with h k
  · change (clamp ((u (((indexing c).symm (indexing c ⟨j, h⟩)).val)).val)).val = _
    rw [(indexing c).symm_apply_apply]; exact clamp_val (abs_le.mpr (u j).property)
  · exact ((low _).mp ((congrFun m j).trans k)).symm
  · have eq : code c.val j = 2 := by have t := (code c.val j).isLt; omega
    exact ((high _).mp ((congrFun m j).trans eq)).symm

private lemma in_probe {n : ℕ} (c : Index n) (u : Cube) (m : mark u = code c.val) :
    probe c u ∈ ball 0 1 := by
  apply (ball_cond _).mpr; intro i; apply (middle _).mp
  change mark u _ = 1; rw [m]; exact ((indexing c).symm i).property

private abbrev V (n : ℕ) :=
  Fin n → ℝ

private def cellMap {n : ℕ} (c : Index n) (x : V n) : Space :=
  point (fill c x)

private lemma cellC {n : ℕ} (c : Index n) : Continuous (cellMap c) :=
  pointQ.continuous.comp (fillC c)

private lemma unique_lift {n : ℕ} (c : Index n) {x y : V n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ ball 0 1) (eq : cellMap c x = cellMap c y) : x = y := by
  have a : mark (fill c y) = code c.val :=
    (fill_open_iff c (ball_subset_closedBall hy)).mpr hy
  have h := invariant _ _ (from_eq eq); rw [a] at h
  have b : mark (fill c x) = code c.val := by
    by_contra bad
    exact (drop _ _ (refines_fill c x) bad).ne h
  exact
    (read_fill c hx).symm.trans
      ((congrArg (probe c) (canonical_eq b a eq).2).trans
        (read_fill c (ball_subset_closedBall hy)))

private lemma inj_cell {n : ℕ} (c : Index n) : InjOn (cellMap c) (ball 0 1) :=
  fun _ hx _ hy h ↦ unique_lift c (ball_subset_closedBall hx) hy h

private def chart {n : ℕ} (c : Index n) : PartialEquiv (V n) Space :=
  InjOn.toPartialEquiv (cellMap c) (ball 0 1) (inj_cell c)

-- Over an open cell even the closed characteristic cube has unique preimages.
-- Images of closed subsets of that compact cube therefore detect inverse continuity.
private lemma inverseC {n : ℕ} (c : Index n) :
    ContinuousOn (chart c).symm (chart c).target := by
  let f := cellMap c; let T := f '' ball 0 1
  change ContinuousOn (chart c).symm T; apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_isClosed.mpr; intro S hS
  have cl : IsClosed (f '' (closedBall (0 : V n) 1 ∩ S)) :=
    ((isCompact_closedBall _ _).inter_right hS).image (cellC c) |>.isClosed
  convert cl.preimage (continuous_subtype_val (p := fun z ↦ z ∈ T)) using 1; ext z
  change (chart c).symm z.val ∈ S ↔ ∃ x, x ∈ closedBall (0 : V n) 1 ∩ S ∧ f x = z.val
  obtain ⟨x, hx, e⟩ := z.property
  have inv : (chart c).symm z.val = x := e ▸ (chart c).left_inv hx; rw [inv]
  exact
    ⟨fun m ↦ ⟨x, ⟨ball_subset_closedBall hx, m⟩, e⟩, fun ⟨y, ⟨hy, ys⟩, ey⟩ ↦
      unique_lift c hy hx (ey.trans e.symm) ▸ ys⟩

private lemma lower {n : ℕ} (c : Index n) {x : V n} (hx : x ∈ sphere 0 1) :
    ∃ m < n, ∃ d : Index m, cellMap c x ∈ cellMap d '' closedBall 0 1 := by
  have bound : x ∈ closedBall 0 1 := sphere_subset_closedBall hx
  have notOpen : x ∉ ball 0 1 := by
    rw [mem_sphere] at hx; rw [mem_ball, hx]
    exact lt_irrefl _
  let u := fill c x
  have h : dim (mark u) < n :=
    c.property ▸
      drop _ _ (refines_fill c x) (fun eq ↦ notOpen ((fill_open_iff c bound).mp eq))
  obtain ⟨d, v, hv, e⟩ := rep_point u; let m := dim (code d)
  let idx : Index m := ⟨d, rfl⟩; have b := invariant _ _ (from_eq e); rw [hv] at b
  refine
    ⟨m, by change dim (code d) < n; rw [b]; exact h, idx, probe idx v,
      ball_subset_closedBall (in_probe idx v hv), ?_⟩
  change point (fill idx (probe idx v)) = point u; rw [recover idx v hv, e]

private def canon (c : Fin 10) : Index (dim (code c)) :=
  ⟨c, rfl⟩

private lemma all_cells (z : Space) :
    ∃ c : Fin 10, z ∈ cellMap (canon c) '' closedBall 0 1 := by
  obtain ⟨u, rfl⟩ := pointQ.surjective z; obtain ⟨c, v, hv, e⟩ := rep_point u
  refine ⟨c, probe (canon c) v, ball_subset_closedBall (in_probe _ v hv), ?_⟩
  change point (fill _ _) = _; rw [recover (canon c) v hv]; exact e

private lemma disjoint_cells :
    (univ : Set (Σ n, Index n)).PairwiseDisjoint (fun ni ↦ cellMap ni.2 '' ball 0 1) := by
  intro ⟨n, c⟩ _ ⟨m, d⟩ _ ne; apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  have h : d.val = c.val :=
    (canonical_eq ((fill_open_iff d (ball_subset_closedBall hy)).mpr hy)
        ((fill_open_iff c (ball_subset_closedBall hx)).mpr hx) e).1
  have eq : m = n :=
    d.property.symm.trans ((congrArg (fun k ↦ dim (code k)) h).trans c.property)
  subst m; exact ne (congrArg (Sigma.mk n) (Subtype.ext h.symm))

private instance finiteIndex (n : ℕ) : Fintype (Index n) :=
  inferInstanceAs (Fintype { c : Fin 10 // dim (code c) = n })

/-- The CW structure on the whole of `Space`. Its open cells are the classes of the relatively
open faces of the cube, in every dimension, under the face identifications; each
characteristic map parametrizes a representative face and then projects to `Space`. -/
@[implicit_reducible]
def decomposition : CWComplex (univ : Set Space) where
  cell := Index
  map _ := chart
  source_eq _ _ := rfl
  continuousOn _ c := (cellC c).continuousOn
  continuousOn_symm _ c := inverseC c
  pairwiseDisjoint' := disjoint_cells
  mapsTo' n c := by
    refine ⟨fun _ ↦ Finset.univ, ?_⟩; intro x h
    obtain ⟨m, lt, d, w⟩ := lower c h; apply mem_iUnion.mpr
    refine
      ⟨m, mem_iUnion.mpr ⟨lt, mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨Finset.mem_univ _, w⟩⟩⟩⟩
  closed' S _ h := by
    have eq : S = ⋃ c : Fin 10, S ∩ cellMap (canon c) '' closedBall 0 1 := by
      ext z
      rw [mem_iUnion]; constructor
      · intro m; obtain ⟨c, h⟩ := all_cells z; exact ⟨c, m, h⟩
      · rintro ⟨_, m, _⟩; exact m
    rw [eq]; exact isClosed_iUnion_of_finite (fun c ↦ h _ (canon c))
  union' := by
    apply eq_univ_of_forall; intro z; obtain ⟨c, h⟩ := all_cells z
    apply mem_iUnion.mpr; exact ⟨_, mem_iUnion.mpr ⟨canon c, h⟩⟩

private lemma dims : ∀ c : Fin 10, dim (code c) ≤ 3 := by decide

private lemma index_card (n : ℕ) :
    Nat.card (Index n) = Fintype.card { c : Fin 10 // dim (code c) = n } := by
  rw [Nat.card_eq_fintype_card]; rfl

/-- **The quarter-turn screw cube has two vertices, four edges, three faces and one 3-cell.**

The quarter-turn quotient of the cube admits a CW structure on its whole underlying space with
two zero-cells, four one-cells, three two-cells and one three-cell. There are no cells of
dimension four or higher.

Source: This computation is posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.2,
Exercise 14, printed p. 54 (not read; unverified). -/
theorem cell_counts :
    letI := decomposition
    Nat.card (Topology.CWComplex.cell (univ : Set Space) 0) = 2 ∧
      Nat.card (Topology.CWComplex.cell (univ : Set Space) 1) = 4 ∧
        Nat.card (Topology.CWComplex.cell (univ : Set Space) 2) = 3 ∧
          Nat.card (Topology.CWComplex.cell (univ : Set Space) 3) = 1 ∧
            ∀ n : ℕ, IsEmpty (Topology.CWComplex.cell (univ : Set Space) (n + 4)) := by
  change
    Nat.card (Index 0) = 2 ∧
      Nat.card (Index 1) = 4 ∧
        Nat.card (Index 2) = 3 ∧ Nat.card (Index 3) = 1 ∧ ∀ n, IsEmpty (Index (n + 4))
  rw [index_card, index_card, index_card, index_card]
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩; intro n
  exact ⟨fun c ↦ by have h := dims c.val; have e := c.property; omega⟩

attribute [local instance] decomposition
/-- The $n$-skeleton of `decomposition`. -/
def skeleton (n : ℕ) : Set Space :=
  Topology.CWComplex.skeleton (univ : Set Space) n

/-- The number of coordinates of a cube point that lie strictly between $-1$ and $1$. -/
def dimension (u : Cube) :=
  Nat.card { j : Fin 3 // |(u j).val| < 1 }

private lemma dimension_mark (u : Cube) : dimension u = dim (mark u) := by
  let e : { j : Fin 3 // |(u j).val| < 1 } ≃ { j : Fin 3 // mark u j = 1 } :=
    Equiv.subtypeEquivRight (fun j ↦ (middle (u j)).symm)
  exact (Nat.card_congr e).trans Nat.card_eq_fintype_card

/-- **The free coordinates of a cube representative determine its CW skeleton membership.**

A point represented in the centered quarter-turn screw cube belongs to the $n$-skeleton of the
constructed CW structure if and only if at most $n$ of its three coordinates are strictly
between $-1$ and $1$.

Source: Derived here for the screw cube posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.2,
Exercise 14, printed p. 54 (not read; unverified). -/
lemma skeleton_iff (n : ℕ) (u : Cube) : point u ∈ skeleton n ↔ dimension u ≤ n := by
  rw [dimension_mark]
  change point u ∈ Topology.CWComplex.skeleton (univ : Set Space) (n : ℕ∞) ↔ _
  rw [Topology.CWComplex.mem_skeleton_iff]; constructor
  · rintro ⟨m, le, c, x, bound, eq⟩; change Index m at c
    change cellMap c x = point u at eq; have h := invariant _ _ (from_eq eq)
    rw [(fill_open_iff c (ball_subset_closedBall bound)).mpr bound, c.property] at h
    rw [← h]; exact_mod_cast le
  · intro le; obtain ⟨c, v, hv, e⟩ := rep_point u; have h := invariant _ _ (from_eq e)
    rw [hv] at h
    refine
      ⟨dim (code c), by exact_mod_cast (h.trans_le le), canon c, probe (canon c) v,
        in_probe _ v hv, ?_⟩
    change point (fill _ _) = point u; rw [recover (canon c) v hv, e]

private lemma on_axis (i : Fin 3) (t : unitInterval) :
    point (axisPath i t) ∈ skeleton 1 := by
  rw [skeleton_iff, dimension_mark]
  have mono : ∀ q : Ptn, ∀ i : Fin 3, (∀ j, j ≠ i → q j = 0) → dim q ≤ 1 := by decide
  exact mono _ i (fun j ne ↦ (low _).mpr (axis_fixed i j t ne))

lemma loops_in_skeleton (i : Fin 3) (t : unitInterval) : edgeLoop i t ∈ skeleton 1 := by
  rw [edge_loop_path]; split_ifs <;> exact on_axis ..

private def lo : Side :=
  ⟨-1, by norm_num, by norm_num⟩

private def hi : Side :=
  ⟨1, by norm_num, by norm_num⟩

private def scalar (t : unitInterval) : Side :=
  ⟨2 * t.val - 1, by linarith [t.2.1], by linarith [t.2.2]⟩

private def faceFill {X : Type} (l : X) (i : Fin 3) (a b : X) : Fin 3 → X :=
  ![![l, a, b], ![b, l, a], ![a, b, l]] i

private def outline {X : Type} (l h u v : X) : Fin 4 → X × X :=
  ![(u, l), (h, u), (v, h), (l, v)]

def face (i : Fin 3) (s : unitInterval × unitInterval) : Space :=
  point (faceFill lo i (scalar s.1) (scalar s.2))

def rim (i : Fin 3) (e : Fin 4) (t : unitInterval) : Space :=
  face i (outline 0 1 t (unitInterval.symm t) e)

private def rimCode (i : Fin 3) (e : Fin 4) (l h u v : Fin 3) :=
  faceFill l i (outline l h u v e).1 (outline l h u v e).2

private def edgeTable : Fin 3 → Fin 4 → Fin 4 :=
  ![![1, 3, 2, 0], ![0, 1, 2, 3], ![3, 0, 2, 1]]

-- Use the four one-cell representatives at positions 2 through 5 of the face table.
private def ec (j : Fin 4) : Fin 10 :=
  ⟨j.val + 2, by omega⟩

private lemma eDim : ∀ j : Fin 4, dim (code (ec j)) = 1 := by decide

private def vc (j : Fin 2) : Fin 10 :=
  Fin.castLE (by decide) j

private lemma vDim : ∀ j : Fin 2, dim (code (vc j)) = 0 := by decide

private def openPart (c : Fin 10) : Set Space :=
  cellMap (canon c) '' ball 0 1

private lemma in_part (u : Cube) (c : Fin 10) :
    point u ∈ openPart c ↔ Related (mark u) (code c) := by
  constructor
  · rintro ⟨x, h, e⟩; have eq := from_eq e.symm
    rw [(fill_open_iff (canon c) (ball_subset_closedBall h)).mpr h] at eq; exact eq
  · intro h; obtain ⟨d, v, hv, eq⟩ := rep_point u; have h₂ := from_eq eq.symm
    rw [hv] at h₂
    have unique :
      ∀ q : Ptn, ∀ c d : Fin 10, Related q (code c) → Related q (code d) → c = d := by
      decide
    obtain rfl := unique _ d c h₂ h
    exact
      ⟨probe (canon d) v, in_probe _ v hv, (congrArg point (recover _ v hv)).trans eq⟩

def edgeRegion (j : Fin 4) :=
  openPart (ec j)

def cornerRegion (j : Fin 2) :=
  openPart (vc j)

private lemma mark_face (i : Fin 3) (a b : Side) :
    mark (faceFill lo i a b) = faceFill (0 : Fin 3) i (slot a.val) (slot b.val) := by
  funext k
  fin_cases i <;> fin_cases k <;>
    first
    | rfl
    | exact (low _).mpr rfl

private lemma scalar_mark (t : unitInterval) (a : 0 < t) (b : t < 1) :
    slot (scalar t).val = 1 := by
  apply (middle _).mpr; rw [abs_lt]
  change 0 < t.val at a; change t.val < 1 at b
  change -1 < 2 * t.val - 1 ∧ 2 * t.val - 1 < 1; constructor <;> linarith

private lemma scalar_lo : slot (scalar 0).val = 0 :=
  (low _).mpr (by change 2 * (0 : ℝ) - 1 = -1; ring)

private lemma scalar_hi : slot (scalar 1).val = 2 :=
  (high _).mpr (by change 2 * (1 : ℝ) - 1 = 1; ring)

private lemma map_outline (e : Fin 4) (t : unitInterval) :
    let p := outline (0 : unitInterval) 1 t (unitInterval.symm t) e
    (slot (scalar p.1).val, slot (scalar p.2).val) =
      outline (0 : Fin 3) 2 (slot (scalar t).val)
        (slot (scalar (unitInterval.symm t)).val) e := by
  fin_cases e <;>
    first
    | exact Prod.ext rfl scalar_lo
    | exact Prod.ext scalar_hi rfl
    | exact Prod.ext rfl scalar_hi
    | exact Prod.ext scalar_lo rfl

private lemma rim_iff (i : Fin 3) (e : Fin 4) (t : unitInterval) (c : Fin 10) :
    rim i e t ∈ openPart c ↔
      Related
        (rimCode i e 0 2 (slot (scalar t).val) (slot (scalar (unitInterval.symm t)).val))
        (code c) := by
  unfold rim face; rw [in_part, mark_face]
  have eq := congrArg (fun p : Fin 3 × Fin 3 ↦ faceFill 0 i p.1 p.2) (map_outline e t)
  exact iff_of_eq (congrArg (fun p ↦ Related p (code c)) eq)

def rimEdges : Fin 3 → Fin 4 → Fin 4 :=
  edgeTable

lemma face_edges (i : Fin 3) (e : Fin 4) (t : unitInterval) (a : 0 < t) (b : t < 1) :
    rim i e t ∈ edgeRegion (rimEdges i e) := by
  change rim i e t ∈ openPart _
  rw [rim_iff, scalar_mark t a b,
    scalar_mark (unitInterval.symm t)
      (by change 0 < 1 - t.val; linarith [show t.val < 1 from b])
      (by change 1 - t.val < 1; linarith [show 0 < t.val from a])]
  exact (by decide : ∀ i e, Related (rimCode i e 0 2 1 1) (code (ec (rimEdges i e)))) i e

lemma rim_vertices (i : Fin 3) (e : Fin 4) :
    rim i e 0 ∈ cornerRegion (Fin.ofNat 2 e.val) ∧
      rim i e 1 ∈ cornerRegion (Fin.ofNat 2 (e.val + 1)) := by
  change rim i e 0 ∈ openPart _ ∧ rim i e 1 ∈ openPart _
  rw [rim_iff, rim_iff, unitInterval.symm_zero, unitInterval.symm_one, scalar_lo,
    scalar_hi]
  exact
    (by decide :
        ∀ i e,
          Related (rimCode i e 0 2 0 2) (code (vc (Fin.ofNat 2 e.val))) ∧
            Related (rimCode i e 0 2 2 0) (code (vc (Fin.ofNat 2 (e.val + 1)))))
      i e

lemma edge_order : rimEdges = ![![1, 3, 2, 0], ![0, 1, 2, 3], ![3, 0, 2, 1]] := by rfl

lemma edgeRegion_cell (j : Fin 4) :
    ∃ c : RelCWComplex.cell (univ : Set Space) 1,
      edgeRegion j = RelCWComplex.openCell (C := univ) 1 c := by
  have eq (k : Fin 10) (n : ℕ) (h : dim (code k) = n) :
    cellMap (canon k) '' ball 0 1 = cellMap (⟨k, h⟩ : Index n) '' ball 0 1 := by
    subst n
    rfl
  exact ⟨(⟨ec j, eDim j⟩ : Index 1), eq _ _ _⟩

/-- **Two loops in the one-skeleton generate the fundamental group of the screw cube.**

From the all-negative corner follow a positive coordinate edge, and then the reverse of the
positive $x$-edge in the quotient. All three such loops lie in the one-skeleton of the
constructed CW structure. The classes starting along the $y$- and $z$-edges generate the
entire based fundamental group.

Source: Derived here for the screw cube posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.2,
Exercise 14, printed p. 54 (not read; unverified). -/
lemma geometric_generators :
    (∀ i : Fin 3, ∀ t : unitInterval, edgeLoop i t ∈ skeleton 1) ∧
      Subgroup.closure
          ({FundamentalGroup.fromPath (.mk (edgeLoop 1)),
              FundamentalGroup.fromPath (.mk (edgeLoop 2))} :
            Set (FundamentalGroup Space (point corner))) =
        ⊤ :=
  ⟨loops_in_skeleton, edge_generators⟩

private def fc (i : Fin 3) : Fin 10 :=
  ⟨i.val + 6, by omega⟩

private lemma fDim : ∀ i : Fin 3, dim (code (fc i)) = 2 := by decide

def faceRegion (i : Fin 3) :=
  openPart (fc i)

private lemma actual_cell {k : Fin 10} {n : ℕ} (h : dim (code k) = n) :
    ∃ d : RelCWComplex.cell (univ : Set Space) n,
      openPart k = RelCWComplex.openCell (C := univ) n d :=
  by subst n; exact ⟨canon k, rfl⟩

lemma region_dimensions :
    (∀ j : Fin 2,
        ∃ c : RelCWComplex.cell (univ : Set Space) 0,
          cornerRegion j = RelCWComplex.openCell (C := univ) 0 c) ∧
      (∀ j : Fin 4,
          ∃ c : RelCWComplex.cell (univ : Set Space) 1,
            edgeRegion j = RelCWComplex.openCell (C := univ) 1 c) ∧
        (∀ j : Fin 3,
          ∃ c : RelCWComplex.cell (univ : Set Space) 2,
            faceRegion j = RelCWComplex.openCell (C := univ) 2 c) :=
  ⟨fun j ↦ actual_cell (vDim j), edgeRegion_cell, fun j ↦ actual_cell (fDim j)⟩

lemma face_inside (i : Fin 3) (s t : unitInterval) (hs : 0 < s ∧ s < 1)
    (ht : 0 < t ∧ t < 1) : face i (s, t) ∈ faceRegion i := by
  change point _ ∈ openPart _
  rw [in_part, mark_face, scalar_mark s hs.1 hs.2, scalar_mark t ht.1 ht.2]
  exact .inl ((by decide : ∀ i : Fin 3, faceFill (0 : Fin 3) i 1 1 = code (fc i)) i)

/-- **The three square boundaries of the screw cube have explicit edge and vertex itineraries.**

Number the edges from zero to three using their chosen cube representatives. On the lower
$x$-, $y$- and $z$-faces, respectively, the four boundary sides run through open edges in
orders $(1,3,2,0)$, $(0,1,2,3)$ and $(3,0,2,1)$. In all three orders the initial vertex of
side $e$ has label $e\bmod 2$ and its terminal vertex has label $(e+1)\bmod 2$.

Source: Derived here for the screw cube posed as an exercise in A. Hatcher, [*Algebraic
Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), the author’s online edition, §1.2,
Exercise 14, printed p. 54 (not read; unverified). -/
theorem face_boundary :
    rimEdges = ![![1, 3, 2, 0], ![0, 1, 2, 3], ![3, 0, 2, 1]] ∧
      ∀ i : Fin 3,
        ∀ e : Fin 4,
          (∀ t : unitInterval, 0 < t → t < 1 → rim i e t ∈ edgeRegion (rimEdges i e)) ∧
            rim i e 0 ∈ cornerRegion (Fin.ofNat 2 e.val) ∧
              rim i e 1 ∈ cornerRegion (Fin.ofNat 2 (e.val + 1)) :=
  ⟨edge_order, fun i e ↦ ⟨face_edges i e, rim_vertices i e⟩⟩

end Cells
end QuaternionScrew
