/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.TripodBandModel
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Tactic

/-! # The cells and marked retracts of the tripod mapping torus -/
public noncomputable section
open Function Set Topology Metric
namespace TripodBands
namespace Cells
local notation "I" => unitInterval
local notation "Side" => Icc (-1:ℝ) 1
local notation "Cube" => Fin 2 → Side
private abbrev Ptn :=
  Fin 2 → Fin 3

private abbrev Label :=
  Fin 3 × Ptn

private def convertI (x : Side) : I :=
  ⟨(x.val + 1) / 2, by constructor <;> linarith [x.property.1, x.property.2]⟩

private def backI (x : I) : Side :=
  ⟨2 * x.val - 1, by constructor <;> linarith [x.property.1, x.property.2]⟩

private lemma conv_back (x : I) : convertI (backI x) = x := by
  apply Subtype.ext
  change (2 * x.val - 1 + 1) / 2 = x.val; ring

private lemma conv_inj : Injective convertI := by
  intro a b e; apply Subtype.ext
  have h : (a.val + 1) / 2 = (b.val + 1) / 2 := congrArg Subtype.val e; linarith

private lemma convC : Continuous convertI :=
  ((continuous_subtype_val.add continuous_const).div_const _).subtype_mk _

private def put (j : Fin 3) (u : Cube) : Space :=
  point j (convertI (u 0)) (convertI (u 1))

private lemma putC (j : Fin 3) : Continuous (put j) :=
  (pointC j).comp
    ((convC.comp (continuous_apply 0)).prodMk (convC.comp (continuous_apply 1)))

private def slot (r : ℝ) : Fin 3 :=
  if r = -1 then 0 else if r = 1 then 2 else 1

private def mark (u : Cube) : Ptn := fun i ↦ slot (u i).val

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

private def dim (p : Ptn) : ℕ :=
  Fintype.card { j : Fin 2 // p j = 1 }

-- At the upper time seam use the representative at time zero on the permuted arm.
-- At radius zero all arm labels represent the hub, so use arm zero.
private def norm (p : Label) : Label :=
  (if p.2 0 = 0 then 0 else if p.2 1 = 2 then flip p.1 else p.1,
    ![p.2 0, if p.2 1 = 2 then 0 else p.2 1])

private def normal (p : Label) : Prop :=
  norm p = p

private lemma norm_dim : ∀ p : Label, dim (norm p).2 = dim p.2 := by decide

private instance decNormal (p : Label) : Decidable (normal p) :=
  inferInstanceAs (Decidable (norm p = p))

private lemma norm_normal : ∀ p : Label, normal (norm p) := by decide

private lemma coord0 (r : Side) : convertI r = 0 ↔ r.val = -1 := by
  constructor
  · intro h; have e := congrArg Subtype.val h
    change (r.val + 1) / 2 = 0 at e; linarith
  · intro h; apply Subtype.ext
    change (r.val + 1) / 2 = 0; rw [h]; ring

private lemma coord1 (r : Side) : convertI r = 1 ↔ r.val = 1 := by
  constructor
  · intro h; have e := congrArg Subtype.val h
    change (r.val + 1) / 2 = 1 at e; linarith
  · intro h; apply Subtype.ext
    change (r.val + 1) / 2 = 1; rw [h]; ring

private def compatible (a b : Label) : Prop :=
  a.2 0 = b.2 0 ∧
    ((a.2 1 = b.2 1 ∧ (a.2 0 = 0 ∨ a.1 = b.1)) ∨
      (((a.2 1 = 2 ∧ b.2 1 = 0) ∨ (a.2 1 = 0 ∧ b.2 1 = 2)) ∧
        (a.2 0 = 0 ∨ flip a.1 = b.1)))

private instance decCompatible (a b : Label) : Decidable (compatible a b) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

private lemma norm_eq : ∀ a b : Label, compatible a b → norm a = norm b := by decide

private lemma from_eq {i j : Fin 3} {u v : Cube} (h : put i u = put j v) :
    norm (i, mark u) = norm (j, mark v) := by
  apply norm_eq; rcases (point_eq ..).mp h with ⟨er, e⟩
  have a : u 0 = v 0 := conv_inj er; refine ⟨congrArg (fun z : Side ↦ slot z.val) a, ?_⟩
  rcases e with ⟨et, l⟩ | ⟨ab, l⟩
  · exact
      .inl
        ⟨congrArg (fun z : Side ↦ slot z.val) (conv_inj et),
          l.imp (fun q ↦ (low _).mpr ((coord0 _).mp q)) id⟩
  · right; refine ⟨?_, l.imp (fun q ↦ (low _).mpr ((coord0 _).mp q)) id⟩
    rcases ab with ⟨x, y⟩ | ⟨x, y⟩
    · exact .inl ⟨(high _).mpr ((coord1 _).mp x), (low _).mpr ((coord0 _).mp y)⟩
    · exact .inr ⟨(low _).mpr ((coord0 _).mp x), (high _).mpr ((coord1 _).mp y)⟩

private abbrev Code :=
  { p : Label // normal p }

private def code (c : Code) : Ptn :=
  c.val.2

private def tag (c : Code) : Fin 3 :=
  c.val.1

private lemma no_top : ∀ c : Code, code c 1 ≠ 2 := by decide

private lemma canonical_eq {c d : Code} {u v : Cube} (a : mark u = code c)
    (b : mark v = code d) (e : put (tag c) u = put (tag d) v) : c = d ∧ u = v := by
  have h := from_eq e; rw [a, b] at h; change norm c.val = norm d.val at h
  have cd : c = d := Subtype.ext (c.property.symm.trans (h.trans d.property))
  refine ⟨cd, ?_⟩
  obtain ⟨x, y⟩ := (point_eq ..).mp e
  have vt : convertI (u 1) = convertI (v 1) := by
    rcases y with ⟨eq, _⟩ | ⟨⟨l, _⟩ | ⟨_, l⟩, _⟩
    · exact eq
    · exact (no_top c (by rw [← a]; exact (high _).mpr ((coord1 _).mp l))).elim
    · exact (no_top d (by rw [← b]; exact (high _).mpr ((coord1 _).mp l))).elim
  funext j; fin_cases j
  · exact conv_inj x
  · exact conv_inj vt

private lemma rep_point (i : Fin 3) (u : Cube) :
    ∃ c : Code, ∃ v : Cube, mark v = code c ∧ put (tag c) v = put i u := by
  let l : Label := (i, mark u); let c : Code := ⟨norm l, norm_normal l⟩
  let v : Cube := ![u 0, if mark u 1 = 2 then backI 0 else u 1]; refine ⟨c, v, ?_, ?_⟩
  · funext j; fin_cases j
    · rfl
    · change
        slot (if mark u 1 = 2 then backI 0 else u 1).val =
          if mark u 1 = 2 then 0 else mark u 1
      split_ifs
      · apply (low _).mpr; norm_num [backI]
      · rfl
  · apply (point_eq ..).mpr; refine ⟨rfl, ?_⟩
    by_cases ht : mark u 1 = 2
    · right; refine ⟨.inr ⟨?_, (coord1 _).mpr ((high _).mp ht)⟩, ?_⟩
      · change convertI (if mark u 1 = 2 then backI 0 else u 1) = 0
        rw [ite_eq_left ht, conv_back]
      · by_cases hr : mark u 0 = 0
        · exact .inl ((coord0 _).mpr ((low _).mp hr))
        · right
          change flip (if mark u 0 = 0 then 0 else if mark u 1 = 2 then flip i else i) = i
          rw [ite_eq_right hr, ite_eq_left ht]; fin_cases i <;> decide
    · left; refine ⟨?_, ?_⟩
      · change convertI (if mark u 1 = 2 then backI 0 else u 1) = _; rw [ite_eq_right ht]
      · by_cases hr : mark u 0 = 0
        · exact .inl ((coord0 _).mpr ((low _).mp hr))
        · right
          change (if mark u 0 = 0 then 0 else if mark u 1 = 2 then flip i else i) = i
          rw [ite_eq_right hr, ite_eq_right ht]

private def refines (p q : Ptn) : Prop :=
  ∀ j : Fin 2, p j ≠ 1 → q j = p j

private instance decRefines (p q : Ptn) : Decidable (refines p q) :=
  inferInstanceAs (Decidable (∀ j : Fin 2, p j ≠ 1 → q j = p j))

private lemma drop : ∀ p q : Ptn, refines p q → q ≠ p → dim q < dim p := by decide

/-- The index type of the $n$-cells of `decomposition`: the normalized face labels of dimension
$n$. -/
def Index (n : ℕ) :=
  { c : Code // dim (code c) = n }

private def indexing {n : ℕ} (c : Index n) :=
  Fintype.equivFinOfCardEq c.property

private def clamp : ℝ → Side :=
  Set.projIcc (-1) 1 (by norm_num)

private lemma clamp_val {x : ℝ} (h : |x| ≤ 1) : (clamp x).val = x :=
  congrArg Subtype.val (Set.projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (abs_le.mp h))

private lemma clampC : Continuous clamp :=
  continuous_projIcc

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
  funext i; let j := { k : Fin 2 // code c.val k = 1 }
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
  put (tag c.val) (fill c x)

private lemma cellC {n : ℕ} (c : Index n) : Continuous (cellMap c) :=
  (putC _).comp (fillC c)

private lemma unique_lift {n : ℕ} (c : Index n) {x y : V n} (hx : x ∈ closedBall 0 1)
    (hy : y ∈ ball 0 1) (eq : cellMap c x = cellMap c y) : x = y := by
  have a : mark (fill c y) = code c.val :=
    (fill_open_iff c (ball_subset_closedBall hy)).mpr hy
  have h := congrArg (fun l : Label ↦ dim l.2) (from_eq eq)
  change
    dim (norm (tag c.val, mark (fill c x))).2 =
      dim (norm (tag c.val, mark (fill c y))).2 at h
  rw [norm_dim, norm_dim, a] at h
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
  InjOn.toPartialEquiv (cellMap c) (ball 0 1)
    (inj_cell c)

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
  obtain ⟨d, v, hv, e⟩ := rep_point (tag c.val) u; let m := dim (code d)
  let idx : Index m := ⟨d, rfl⟩
  have b := congrArg (fun l : Label ↦ dim l.2) (from_eq e)
  change dim (norm (tag d, mark v)).2 = dim (norm (tag c.val, mark u)).2 at b
  rw [norm_dim, norm_dim, hv] at b
  refine
    ⟨m, by change dim (code d) < n; rw [b]; exact h, idx, probe idx v,
      ball_subset_closedBall (in_probe idx v hv), ?_⟩
  change put (tag d) (fill idx (probe idx v)) = put (tag c.val) u
  rw [recover idx v hv, e]

private def canon (c : Code) : Index (dim (code c)) :=
  ⟨c, rfl⟩

private lemma all_cells (z : Space) :
    ∃ c : Code, z ∈ cellMap (canon c) '' closedBall 0 1 := by
  obtain ⟨i, r, t, rfl⟩ := covers z; let u : Cube := ![backI r, backI t]
  have hu : put i u = point i r t := by
    change point i (convertI (backI r)) (convertI (backI t)) = _
    rw [conv_back, conv_back]
  obtain ⟨c, v, hv, e⟩ := rep_point i u
  refine ⟨c, probe (canon c) v, ball_subset_closedBall (in_probe _ v hv), ?_⟩
  change put (tag c) (fill (canon c) (probe (canon c) v)) = point i r t
  rw [recover (canon c) v hv, e, hu]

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
  inferInstanceAs (Fintype { c : Code // dim (code c) = n })

/-- A CW structure on the whole of `Space` with cells indexed by `Index`. `cell_counts` and
`finite_cells` give its cell counts and finiteness. -/
@[implicit_reducible]
def decomposition : CWComplex (univ : Set Space) where
  cell := Index
  map _ := chart
  source_eq _ _ := rfl
  continuousOn _ c := (cellC c).continuousOn
  continuousOn_symm _ c := inverseC c
  pairwiseDisjoint' := disjoint_cells
  mapsTo' n
    c := by
    refine ⟨fun _ ↦ Finset.univ, ?_⟩; intro x h
    obtain ⟨m, lt, d, w⟩ := lower c h; apply mem_iUnion.mpr
    refine
      ⟨m, mem_iUnion.mpr ⟨lt, mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨Finset.mem_univ _, w⟩⟩⟩⟩
  closed' S _
    h := by
    have eq : S = ⋃ c : Code, S ∩ cellMap (canon c) '' closedBall 0 1 := by
      ext z
      rw [mem_iUnion]; constructor
      · intro m; obtain ⟨c, h⟩ := all_cells z; exact ⟨c, m, h⟩
      · rintro ⟨_, m, _⟩; exact m
    rw [eq]; exact isClosed_iUnion_of_finite (fun c ↦ h _ (canon c))
  union' := by
    apply eq_univ_of_forall; intro z; obtain ⟨c, h⟩ := all_cells z
    apply mem_iUnion.mpr; exact ⟨_, mem_iUnion.mpr ⟨canon c, h⟩⟩

private lemma dims : ∀ c : Code, dim (code c) ≤ 2 := by decide

private lemma index_card (n : ℕ) :
    Nat.card (Index n) = Fintype.card { c : Code // dim (code c) = n } := by
  rw [Nat.card_eq_fintype_card]; rfl

/-- **Four vertices, seven edges and three faces in the tripod mapping torus.**

The indicated CW structure on the entire tripod mapping torus has four zero-cells, seven
one-cells and three two-cells. All higher cell types are empty.

Source: Derived here for the common deformation-retract construction posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge
University Press, 2002; author's online edition, PDF dated 26 October 2022, Chapter 0,
Exercise 17(b), printed p. 19. -/
lemma cell_counts :
    letI := decomposition
    Nat.card (Topology.CWComplex.cell (univ : Set Space) 0) = 4 ∧
      Nat.card (Topology.CWComplex.cell (univ : Set Space) 1) = 7 ∧
        Nat.card (Topology.CWComplex.cell (univ : Set Space) 2) = 3 ∧
          ∀ n : ℕ, IsEmpty (Topology.CWComplex.cell (univ : Set Space) (n + 3)) := by
  change
    Nat.card (Index 0) = 4 ∧
      Nat.card (Index 1) = 7 ∧ Nat.card (Index 2) = 3 ∧ ∀ n, IsEmpty (Index (n + 3))
  rw [index_card, index_card, index_card]; refine ⟨by decide, by decide, by decide, ?_⟩
  intro n; exact ⟨fun c ↦ by have h := dims c.val; have e := c.property; omega⟩

lemma finite_cells :
    letI := decomposition
    CWComplex.Finite (univ : Set Space) := by
  let _ : CWComplex (univ : Set Space) := decomposition
  exact
    { eventually_isEmpty_cell :=
        Filter.eventually_atTop.mpr
          ⟨3, fun n hn ↦ by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
            rw [Nat.add_comm]; exact cell_counts.2.2.2 m⟩
      finite_cell := fun n ↦ (inferInstance : Finite (Index n)) }

end Cells

/-- **An annulus and a Möbius band as deformation retracts of one two-dimensional CW complex.**

There is a finite two-dimensional CW complex with two subspaces, one homeomorphic to the
annulus and the other to the Möbius band. Each is a strong deformation retract of the whole
complex: the homotopy from the identity to the retraction fixes its target pointwise
throughout.

Source: The common deformation-retract construction is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press,
2002; author's online edition, PDF dated 26 October 2022, Chapter 0, Exercise 17(b), printed p. 19.
-/
theorem common_retracts :
    letI := Cells.decomposition
    CWComplex.Finite (univ : Set Space) ∧
      Nat.card (Topology.CWComplex.cell (univ : Set Space) 2) = 3 ∧
        (∀ n : ℕ, IsEmpty (Topology.CWComplex.cell (univ : Set Space) (n + 3))) ∧
          Nonempty ((Circle × unitInterval) ≃ₜ surface true) ∧
            Nonempty (Mobius ≃ₜ surface false) ∧
              ∀ b : Bool,
                ∃ p : C(Space, surface b),
                  ∃ H :
                    (ContinuousMap.id Space).Homotopy
                      ((ContinuousMap.subtypeVal (surface b)).comp p),
                    ∀ t : unitInterval, ∀ x : surface b, H (t, x.val) = x.val := by
  let _ : CWComplex (univ : Set Space) := Cells.decomposition
  exact
    ⟨Cells.finite_cells, Cells.cell_counts.2.2.1, Cells.cell_counts.2.2.2,
      ⟨((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.prodCongr
              (Homeomorph.refl _)).trans
          annulus⟩,
      ⟨mobius⟩, fun b ↦ ⟨retract b, deformation b, relative b⟩⟩

end TripodBands
