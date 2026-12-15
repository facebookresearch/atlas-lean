/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Category.TopCat.Sphere
public import MathlibExt.Topology.Sphere.DiskBoundaryQuotient
public import MathlibExt.Topology.Sphere.StandardCover
public import MathlibExt.Topology.Convenient.QuotientProduct

/-!
# The product of the circle with a CW complex

The standard circle $S^1$, the unit sphere of $\mathbb R^2$, has a CW structure with one
$0$-cell, its north pole, and one $1$-cell, whose characteristic map collapses the boundary of
the interval $[-1,1]$ to the north pole. For a Hausdorff space $X$ with a classical CW structure,
the product $S^1\times X$ carries the product CW structure: an $n$-cell $e^0\times e$ for each
$n$-cell $e$ of $X$, and an $(n+1)$-cell $e^1\times e$ for each $n$-cell $e$ of $X$. Since the
circle is compact, the product topology is the CW topology.

## References

* [A. Hatcher, *Algebraic Topology* (Chapter 0, “Products”, p. 8)][hatcher2022online].
* [A. Hatcher, *Algebraic Topology* (Appendix, Theorem A.6, p. 524)][hatcher2022online].
-/

@[expose] public section

noncomputable section

open Set Metric Module

universe u

namespace TopCat

instance instCompactSpaceSphere (n : ℕ) : CompactSpace (TopCat.sphere.{u} n) :=
  inferInstanceAs (CompactSpace (TopCat.diskBoundary.{u} (n + 1)))

instance instT2SpaceSphere (n : ℕ) : T2Space (TopCat.sphere.{u} n) :=
  inferInstanceAs (T2Space (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))

end TopCat

namespace Topology.CWComplex

/-! ### The cell structure of the circle -/

/-- The north pole of the standard circle `TopCat.sphere 1`, the unit sphere of `ℝ²`. -/
def circleNorth : TopCat.sphere.{u} 1 := ULift.up (AlgebraicTopology.northPt 1)

theorem finrank_circle :
    finrank ℝ (EuclideanSpace ℝ (Fin (1 + 1))) = finrank ℝ (Fin 1 → ℝ) + 1 := by
  simp

/-- The interval `[-1, 1]`, as the closed unit ball of `Fin 1 → ℝ`, with its boundary collapsed
is the circle, the boundary going to the north pole: the case of
`AlgebraicTopology.diskBoundaryQuotientSphere` for these spaces. -/
def circleQuot :
    Quotient (AlgebraicTopology.diskBoundarySetoid (Fin 1 → ℝ)) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 :=
  AlgebraicTopology.diskBoundaryQuotientSphere (Fin 1 → ℝ) finrank_circle
    (AlgebraicTopology.northPt 1)

theorem norm_const_fin_one (t : ℝ) : ‖(fun _ : Fin 1 => t)‖ = |t| := by
  rw [pi_norm_const, Real.norm_eq_abs]

theorem const_mem_closedBall_iff (t : ℝ) :
    (fun _ : Fin 1 => t) ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ t ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_closedBall_zero_iff, norm_const_fin_one, abs_le, mem_Icc]

/-- **The characteristic map of the circle's `1`-cell.** For $t\in[-1,1]$ it is the class of
$t$ in the interval with its endpoints collapsed, identified with the circle so that the
endpoints go to the north pole; off $[-1,1]$ it is the value at the nearest endpoint, the north
pole. -/
def circleChar (t : ℝ) : TopCat.sphere.{u} 1 :=
  ULift.up (circleQuot (Quotient.mk _ ⟨fun _ => (projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ),
    (const_mem_closedBall_iff _).mpr (projIcc (-1 : ℝ) 1 (by norm_num) t).2⟩))

theorem continuous_circleChar : Continuous circleChar.{u} := by
  refine continuous_uliftUp.comp (circleQuot.continuous.comp (continuous_quotient_mk'.comp ?_))
  exact Continuous.subtype_mk
    (continuous_pi fun _ => continuous_subtype_val.comp continuous_projIcc) _

theorem continuousOn_circleChar : ContinuousOn circleChar.{u} (Icc (-1 : ℝ) 1) :=
  continuous_circleChar.continuousOn

theorem eq_iff_down_eq {a b : TopCat.sphere.{u} 1} : a = b ↔ ULift.down a = ULift.down b :=
  ⟨congrArg _, fun h => ULift.down_injective h⟩

theorem down_circleChar_of_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ULift.down (circleChar.{u} t) =
      circleQuot (Quotient.mk _ ⟨fun _ => t, (const_mem_closedBall_iff t).mpr ht⟩) := by
  have : (projIcc (-1 : ℝ) 1 (by norm_num) t : ℝ) = t := by
    rw [projIcc_of_mem _ ht]
  simp only [circleChar, this]

theorem circleChar_eq_north_iff {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    circleChar.{u} t = circleNorth ↔ |t| = 1 := by
  rw [eq_iff_down_eq, down_circleChar_of_mem ht, circleNorth, circleQuot,
    AlgebraicTopology.diskBoundaryQuotientSphere_eq_pole_iff, norm_const_fin_one]

theorem circleChar_ne_north {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    circleChar.{u} t ≠ circleNorth := by
  rw [Ne, circleChar_eq_north_iff (Ioo_subset_Icc_self ht)]
  exact (abs_lt.mpr ht).ne

theorem circleChar_one : circleChar.{u} 1 = circleNorth :=
  (circleChar_eq_north_iff ⟨by norm_num, le_rfl⟩).mpr (by norm_num)

theorem circleChar_neg_one : circleChar.{u} (-1) = circleNorth :=
  (circleChar_eq_north_iff ⟨le_rfl, by norm_num⟩).mpr (by norm_num)

theorem circleChar_injOn : InjOn circleChar.{u} (Ioo (-1 : ℝ) 1) := by
  intro t ht s hs h
  rw [eq_iff_down_eq, down_circleChar_of_mem (Ioo_subset_Icc_self ht),
    down_circleChar_of_mem (Ioo_subset_Icc_self hs)] at h
  rcases Quotient.exact (circleQuot.injective h) with h3 | ⟨h3, -⟩
  · exact congrFun (congrArg Subtype.val h3) 0
  · simp only [norm_const_fin_one] at h3
    exact absurd h3 (abs_lt.mpr ht).ne

theorem exists_circleChar_eq {s : TopCat.sphere.{u} 1} (hs : s ≠ circleNorth) :
    ∃ t ∈ Ioo (-1 : ℝ) 1, circleChar.{u} t = s := by
  obtain ⟨q, hq⟩ := circleQuot.surjective (ULift.down s)
  obtain ⟨w, rfl⟩ := Quotient.exists_rep q
  have hw : w.val = fun _ => w.val 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have hwI : w.val 0 ∈ Icc (-1 : ℝ) 1 := by
    rw [← const_mem_closedBall_iff, ← hw]; exact w.2
  have hweq : (⟨fun _ => w.val 0, (const_mem_closedBall_iff _).mpr hwI⟩ :
      closedBall (0 : Fin 1 → ℝ) 1) = w := Subtype.ext hw.symm
  have hchar : circleChar.{u} (w.val 0) = s := by
    rw [eq_iff_down_eq, down_circleChar_of_mem hwI, hweq, hq]
  have hne : |w.val 0| ≠ 1 := fun h1 => hs (hchar ▸ (circleChar_eq_north_iff hwI).mpr h1)
  exact ⟨w.val 0, abs_lt.mp (lt_of_le_of_ne (abs_le.mpr hwI) hne), hchar⟩

open Classical in
/-- A section of `circleChar` over the circle minus its north pole, with values in `(-1, 1)`;
it is `0` at the north pole. -/
def circleCharInv (s : TopCat.sphere.{u} 1) : ℝ :=
  if h : ∃ t ∈ Ioo (-1 : ℝ) 1, circleChar.{u} t = s then h.choose else 0

theorem circleCharInv_mem {s : TopCat.sphere.{u} 1} (hs : s ≠ circleNorth) :
    circleCharInv s ∈ Ioo (-1 : ℝ) 1 := by
  have h := exists_circleChar_eq hs
  simp only [circleCharInv, h, dite_true]
  exact h.choose_spec.1

theorem circleChar_circleCharInv {s : TopCat.sphere.{u} 1} (hs : s ≠ circleNorth) :
    circleChar.{u} (circleCharInv s) = s := by
  have h := exists_circleChar_eq hs
  simp only [circleCharInv, h, dite_true]
  exact h.choose_spec.2

theorem circleCharInv_circleChar {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    circleCharInv (circleChar.{u} t) = t := by
  have hs := circleChar_ne_north.{u} ht
  exact circleChar_injOn (circleCharInv_mem hs) ht (circleChar_circleCharInv hs)

theorem continuousOn_circleCharInv :
    ContinuousOn circleCharInv.{u} {s : TopCat.sphere.{u} 1 | s ≠ circleNorth} := by
  refine continuousOn_iff_isClosed.mpr fun F hF => ?_
  refine ⟨circleChar.{u} '' (F ∩ Icc (-1) 1),
    ((isCompact_Icc.of_isClosed_subset (hF.inter isClosed_Icc) inter_subset_right).image
      continuous_circleChar).isClosed, ?_⟩
  ext s
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hsF, hs⟩
    exact ⟨⟨circleCharInv s, ⟨hsF, Ioo_subset_Icc_self (circleCharInv_mem hs)⟩,
      circleChar_circleCharInv hs⟩, hs⟩
  · rintro ⟨⟨t, ⟨htF, htI⟩, rfl⟩, hs⟩
    have htO : t ∈ Ioo (-1 : ℝ) 1 := by
      have : |t| ≠ 1 := fun h => hs ((circleChar_eq_north_iff htI).mpr h)
      exact abs_lt.mp (lt_of_le_of_ne (abs_le.mpr htI) this)
    exact ⟨by rwa [circleCharInv_circleChar htO], hs⟩

theorem exists_circleChar_eq_of_mem_Icc (s : TopCat.sphere.{u} 1) :
    ∃ t ∈ Icc (-1 : ℝ) 1, circleChar.{u} t = s := by
  by_cases hs : s = circleNorth
  · exact ⟨1, ⟨by norm_num, le_rfl⟩, hs ▸ circleChar_one⟩
  · obtain ⟨t, ht, h⟩ := exists_circleChar_eq hs
    exact ⟨t, Ioo_subset_Icc_self ht, h⟩

/-! ### Coordinates on product disks -/

theorem cons_mem_closedBall_iff {k : ℕ} (a : ℝ) (w : Fin k → ℝ) :
    (Fin.cons a w : Fin (k + 1) → ℝ) ∈ closedBall 0 1 ↔
      a ∈ Icc (-1 : ℝ) 1 ∧ w ∈ closedBall 0 1 := by
  simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_succ,
    Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, abs_le, mem_Icc]

theorem cons_mem_ball_iff {k : ℕ} (a : ℝ) (w : Fin k → ℝ) :
    (Fin.cons a w : Fin (k + 1) → ℝ) ∈ ball 0 1 ↔ a ∈ Ioo (-1 : ℝ) 1 ∧ w ∈ ball 0 1 := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_succ,
    Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, abs_lt, mem_Ioo]

theorem mem_closedBall_iff_head_tail {k : ℕ} (z : Fin (k + 1) → ℝ) :
    z ∈ closedBall 0 1 ↔ z 0 ∈ Icc (-1 : ℝ) 1 ∧ Fin.tail z ∈ closedBall 0 1 := by
  conv_lhs => rw [← Fin.cons_self_tail z]
  exact cons_mem_closedBall_iff _ _

theorem mem_ball_iff_head_tail {k : ℕ} (z : Fin (k + 1) → ℝ) :
    z ∈ ball 0 1 ↔ z 0 ∈ Ioo (-1 : ℝ) 1 ∧ Fin.tail z ∈ ball 0 1 := by
  conv_lhs => rw [← Fin.cons_self_tail z]
  exact cons_mem_ball_iff _ _

theorem head_or_tail_of_mem_sphere {k : ℕ} {z : Fin (k + 1) → ℝ} (hz : z ∈ sphere 0 1) :
    |z 0| = 1 ∨ Fin.tail z ∈ sphere (0 : Fin k → ℝ) 1 := by
  have h1 := (mem_closedBall_iff_head_tail z).mp (sphere_subset_closedBall hz)
  have h2 : z ∉ ball 0 1 := by
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ball_zero_iff, hz]
    exact lt_irrefl 1
  rw [mem_ball_iff_head_tail] at h2
  by_cases h0 : |z 0| = 1
  · exact Or.inl h0
  · right
    have h0' : z 0 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (lt_of_le_of_ne (abs_le.mpr h1.1) h0)
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm (mem_closedBall_zero_iff.mp h1.2) (not_lt.mp fun h => h2 ⟨h0', ?_⟩)
    exact mem_ball_zero_iff.mpr h

theorem continuous_finTail {k : ℕ} :
    Continuous (Fin.tail : (Fin (k + 1) → ℝ) → (Fin k → ℝ)) :=
  continuous_pi fun i => continuous_apply i.succ

/-! ### The product cells -/

variable {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]

variable (X) in
/-- The `n`-cells `e¹ × e` of `S¹ × X`: one for each `(n - 1)`-cell `e` of `X`. -/
def LowerCell : ℕ → Type u
  | 0 => PEmpty
  | k + 1 => cell (univ : Set X) k

variable (X) in
/-- The `n`-cells of `S¹ × X`: a cell `e⁰ × e` for each `n`-cell `e` of `X`, and a cell
`e¹ × e` for each `(n - 1)`-cell `e` of `X`. -/
abbrev CircleProdCell (n : ℕ) : Type u := cell (univ : Set X) n ⊕ LowerCell X n

/-- The characteristic map of the cell `e⁰ × e` of `S¹ × X`, for an `n`-cell `e` of `X`. -/
def circleProdBottomMap (n : ℕ) (c : cell (univ : Set X) n) :
    PartialEquiv (Fin n → ℝ) (TopCat.sphere.{u} 1 × X) where
  toFun z := (circleNorth, map n c z)
  invFun p := (map n c).symm p.2
  source := ball 0 1
  target := {circleNorth} ×ˢ (map n c).target
  map_source' z hz := ⟨rfl, (map n c).map_source (by rwa [source_eq])⟩
  map_target' p hp := by rw [← source_eq n c]; exact (map n c).map_target hp.2
  left_inv' z hz := (map n c).left_inv (by rwa [source_eq])
  right_inv' p hp := Prod.ext (hp.1 : p.1 = circleNorth).symm ((map n c).right_inv hp.2)

/-- The characteristic map of the cell `e¹ × e` of `S¹ × X`, for a `k`-cell `e` of `X`: the
first coordinate goes to the circle by `circleChar`, the others to `e`. -/
def circleProdTopMap (k : ℕ) (c : cell (univ : Set X) k) :
    PartialEquiv (Fin (k + 1) → ℝ) (TopCat.sphere.{u} 1 × X) where
  toFun z := (circleChar (z 0), map k c (Fin.tail z))
  invFun p := Fin.cons (circleCharInv p.1) ((map k c).symm p.2)
  source := ball 0 1
  target := {s | s ≠ circleNorth} ×ˢ (map k c).target
  map_source' z hz := by
    rw [mem_ball_iff_head_tail] at hz
    exact ⟨circleChar_ne_north hz.1, (map k c).map_source (by rw [source_eq]; exact hz.2)⟩
  map_target' p hp := by
    rw [cons_mem_ball_iff]
    exact ⟨circleCharInv_mem hp.1, by rw [← source_eq k c]; exact (map k c).map_target hp.2⟩
  left_inv' z hz := by
    rw [mem_ball_iff_head_tail] at hz
    rw [circleCharInv_circleChar hz.1, (map k c).left_inv (by rw [source_eq]; exact hz.2),
      Fin.cons_self_tail]
  right_inv' p hp := by
    rw [Fin.cons_zero, Fin.tail_cons, circleChar_circleCharInv hp.1, (map k c).right_inv hp.2]

/-- The characteristic maps of the product cells of `S¹ × X`. -/
def circleProdMap :
    (n : ℕ) → CircleProdCell X n → PartialEquiv (Fin n → ℝ) (TopCat.sphere.{u} 1 × X)
  | n, .inl c => circleProdBottomMap n c
  | 0, .inr c => PEmpty.elim c
  | k + 1, .inr c => circleProdTopMap k c

theorem circleProdMap_inl (n : ℕ) (c : cell (univ : Set X) n) :
    circleProdMap.{u} n (Sum.inl c) = circleProdBottomMap n c := rfl

theorem circleProdMap_inr (k : ℕ) (c : LowerCell X (k + 1)) :
    circleProdMap.{u} (k + 1) (Sum.inr c) = circleProdTopMap k c := rfl

theorem circleProdBottomMap_apply (n : ℕ) (c : cell (univ : Set X) n) (z : Fin n → ℝ) :
    circleProdBottomMap.{u} n c z = (circleNorth, map n c z) := rfl

theorem circleProdTopMap_apply (k : ℕ) (c : cell (univ : Set X) k) (z : Fin (k + 1) → ℝ) :
    circleProdTopMap.{u} k c z = (circleChar (z 0), map k c (Fin.tail z)) := rfl

theorem continuousOn_circleProdTopMap (k : ℕ) (c : cell (univ : Set X) k) :
    ContinuousOn (circleProdTopMap.{u} k c) (closedBall 0 1) :=
  (continuous_circleChar.comp (continuous_apply 0)).continuousOn.prodMk
    ((continuousOn k c).comp continuous_finTail.continuousOn
      fun z hz => ((mem_closedBall_iff_head_tail z).mp hz).2)

theorem mem_circleProdBottomMap_image_ball {n : ℕ} {c : cell (univ : Set X) n}
    {p : TopCat.sphere.{u} 1 × X} (hp : p ∈ circleProdBottomMap n c '' ball 0 1) :
    p.1 = circleNorth ∧ p.2 ∈ openCell n c := by
  obtain ⟨z, hz, rfl⟩ := hp
  exact ⟨rfl, mem_image_of_mem _ hz⟩

theorem mem_circleProdTopMap_image_ball {k : ℕ} {c : cell (univ : Set X) k}
    {p : TopCat.sphere.{u} 1 × X} (hp : p ∈ circleProdTopMap k c '' ball 0 1) :
    p.1 ≠ circleNorth ∧ p.2 ∈ openCell k c := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [mem_ball_iff_head_tail] at hz
  exact ⟨circleChar_ne_north hz.1, mem_image_of_mem _ hz.2⟩

/-- The bottom cell `e⁰ × e` of a `k`-cell `e`, as a finite family of cells indexed by dimension:
`{e⁰ × e}` in dimension `k` and empty in every other dimension. -/
def bottomCells (k : ℕ) (c : cell (univ : Set X) k) : (m : ℕ) → Finset (CircleProdCell X m) :=
  fun m => by
    classical
    exact if h : m = k then {Sum.inl (cast (congrArg (cell (univ : Set X)) h.symm) c)} else ∅

/-- The top cells `e¹ × e` for `e` in a finite family of cells of `X`, one dimension up. -/
def liftCells (I : (m : ℕ) → Finset (cell (univ : Set X) m)) :
    (m : ℕ) → Finset (CircleProdCell X m)
  | 0 => ∅
  | m + 1 => (I m).map
    (⟨Sum.inr, Sum.inr_injective⟩ : LowerCell X (m + 1) ↪ CircleProdCell X (m + 1))

theorem inl_mem_bottomCells (k : ℕ) (c : cell (univ : Set X) k) :
    (Sum.inl c : CircleProdCell X k) ∈ bottomCells k c k := by
  simp [bottomCells]

theorem inr_mem_liftCells {I : (m : ℕ) → Finset (cell (univ : Set X) m)} {m : ℕ}
    {j : cell (univ : Set X) m} (hj : j ∈ I m) :
    (Sum.inr j : CircleProdCell X (m + 1)) ∈ liftCells I (m + 1) :=
  Finset.mem_map_of_mem _ hj

/-! ### The wedge `S¹ ∨ X` as a subcomplex -/

/-- The cells of the wedge `S¹ × {x₀} ∪ {north} × X` inside `S¹ × X`, for a `0`-cell `c₀` of
`X` at `x₀`: every bottom cell `e⁰ × e`, and the top cell `e¹ × c₀`. -/
def circleWedgeCells (c₀ : cell (univ : Set X) 0) : (n : ℕ) → Set (CircleProdCell X n)
  | 0 => range Sum.inl
  | 1 => range Sum.inl ∪ {Sum.inr c₀}
  | _ + 2 => range Sum.inl

theorem inl_mem_circleWedgeCells (c₀ : cell (univ : Set X) 0) {n : ℕ}
    (d : cell (univ : Set X) n) : (Sum.inl d : CircleProdCell X n) ∈ circleWedgeCells c₀ n := by
  rcases n with _ | _ | n
  · exact mem_range_self d
  · exact Or.inl (mem_range_self d)
  · exact mem_range_self d

theorem eq_of_inr_mem_circleWedgeCells {c₀ : cell (univ : Set X) 0} {n : ℕ}
    {d : LowerCell X n} (hd : (Sum.inr d : CircleProdCell X n) ∈ circleWedgeCells c₀ n) :
    ∃ h : n = 1, (h ▸ d : LowerCell X 1) = c₀ := by
  rcases n with _ | _ | n
  · exact PEmpty.elim d
  · refine ⟨rfl, ?_⟩
    rcases hd with ⟨e, he⟩ | hd
    · exact absurd he Sum.inl_ne_inr
    · exact Sum.inr_injective hd
  · obtain ⟨e, he⟩ := hd
    exact absurd he Sum.inl_ne_inr

variable [T2Space X]

/-- **The characteristic disks present a CW complex as a quotient.** For a Hausdorff space $X$
with a classical CW structure on all of $X$, the map from the disjoint union of one closed disk
for each cell to $X$, given on each disk by the characteristic map of its cell, is a quotient
map.

Source: [A. Hatcher, *Algebraic Topology* (Appendix, Proposition A.2, p. 521)][hatcher2022online],
the restatement of condition (iii). -/
theorem isQuotientMap_sigmaClosedBall :
    IsQuotientMap (fun p : Σ i : (Σ n, cell (univ : Set X) n), closedBall (0 : Fin i.1 → ℝ) 1 =>
      map p.1.1 p.1.2 p.2) := by
  have hc : Continuous (fun p : Σ i : (Σ n, cell (univ : Set X) n),
      closedBall (0 : Fin i.1 → ℝ) 1 => map p.1.1 p.1.2 p.2) :=
    continuous_sigma fun i => (continuousOn i.1 i.2).comp_continuous continuous_subtype_val
      fun w => w.2
  refine (isQuotientMap_iff_isClosed.mpr ⟨?_, fun s => ⟨fun hs => hs.preimage hc, fun hs => ?_⟩⟩)
  · intro x
    have hx : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set X) n), closedCell n j := by
      rw [CWComplex.union]; trivial
    simp only [mem_iUnion] at hx
    obtain ⟨n, j, w, hw, rfl⟩ := hx
    exact ⟨⟨⟨n, j⟩, ⟨w, hw⟩⟩, rfl⟩
  · rw [CWComplex.closed (univ : Set X) s (subset_univ _)]
    intro n j
    have hslice : IsClosed ((Sigma.mk (β := fun i : (Σ n, cell (univ : Set X) n) =>
        closedBall (0 : Fin i.1 → ℝ) 1) ⟨n, j⟩) ⁻¹' ((fun p : Σ i : (Σ n, cell (univ : Set X) n),
          closedBall (0 : Fin i.1 → ℝ) 1 => map p.1.1 p.1.2 p.2) ⁻¹' s)) :=
      hs.preimage continuous_sigmaMk
    have hcpt := hslice.isCompact.image ((continuousOn n j).comp_continuous continuous_subtype_val
      fun w => w.2)
    convert hcpt.isClosed using 1
    ext x
    simp only [mem_inter_iff, mem_image, mem_preimage, Function.comp_apply, Subtype.exists]
    constructor
    · rintro ⟨hxs, w, hw, rfl⟩
      exact ⟨w, hw, hxs, rfl⟩
    · rintro ⟨w, hw, hxs, rfl⟩
      exact ⟨hxs, w, hw, rfl⟩

/-- **The product topology on `S¹ × X` is tested on top cells.** For a Hausdorff space $X$
with a classical CW structure on all of $X$, a subset of $S^1\times X$ is closed when, for each
cell $e$ of $X$, it meets the image of the characteristic map of $e^1\times e$ on the closed
disk in a closed set.

Derived here, from the compactness of the circle. -/
theorem isClosed_of_forall_top (A : Set (TopCat.sphere.{u} 1 × X))
    (hA : ∀ (k : ℕ) (c : cell (univ : Set X) k),
      IsClosed (A ∩ circleProdTopMap k c '' closedBall 0 1)) : IsClosed A := by
  set Ψ := fun p : Σ i : (Σ n, cell (univ : Set X) n), closedBall (0 : Fin i.1 → ℝ) 1 =>
    map p.1.1 p.1.2 p.2 with hΨ
  have hq : IsQuotientMap (Prod.map (id : TopCat.sphere.{u} 1 → TopCat.sphere.{u} 1) Ψ) :=
    isQuotientMap_sigmaClosedBall.prodMap_right
  have hdist : IsQuotientMap (Prod.map (id : TopCat.sphere.{u} 1 → TopCat.sphere.{u} 1) Ψ ∘
      (Homeomorph.prodComm _ _) ∘ (Homeomorph.sigmaProdDistrib).symm) :=
    hq.comp ((Homeomorph.prodComm _ _).isQuotientMap.comp
      (Homeomorph.sigmaProdDistrib).symm.isQuotientMap)
  rw [← hdist.isClosed_preimage, isClosed_sigma_iff]
  rintro ⟨k, c⟩
  -- the slice over the cell `c` of `X`, tested through the top cell `e¹ × c`
  let h : closedBall (0 : Fin (k + 1) → ℝ) 1 →
      closedBall (0 : Fin k → ℝ) 1 × TopCat.sphere.{u} 1 := fun z =>
    (⟨Fin.tail z.1, ((mem_closedBall_iff_head_tail z.1).mp z.2).2⟩, circleChar (z.1 0))
  have hcont : Continuous h :=
    (Continuous.subtype_mk (continuous_finTail.comp continuous_subtype_val) _).prodMk
      (continuous_circleChar.comp ((continuous_apply 0).comp continuous_subtype_val))
  have hsurj : Function.Surjective h := by
    rintro ⟨w, s⟩
    obtain ⟨t, ht, rfl⟩ := exists_circleChar_eq_of_mem_Icc s
    refine ⟨⟨Fin.cons t w.1, (cons_mem_closedBall_iff t w.1).mpr ⟨ht, w.2⟩⟩, ?_⟩
    simp only [h, Fin.tail_cons, Fin.cons_zero]
  have hhq : IsQuotientMap h := IsQuotientMap.of_surjective_continuous hsurj hcont
  rw [← hhq.isClosed_preimage]
  have hK := (hA k c).preimage ((continuousOn_circleProdTopMap k c).comp_continuous
    continuous_subtype_val fun z => z.2)
  convert hK using 1
  ext z
  exact ⟨fun hz => ⟨hz, mem_image_of_mem _ z.2⟩, fun hz => hz.1⟩

/-- **The product CW structure on `S¹ × X`.** For a Hausdorff space $X$ with a classical CW
structure, the product of the standard circle with $X$ has the CW structure with an $n$-cell
$e^0\times e$ for each $n$-cell $e$ of $X$ and an $(n+1)$-cell $e^1\times e$ for each $n$-cell
$e$ of $X$; here $e^0$ is the north pole and $e^1$ the rest of the circle. The topology is the
product topology, the circle being compact.

Source: [A. Hatcher, *Algebraic Topology* (Chapter 0, “Products”, p. 8)][hatcher2022online]
and [A. Hatcher, *Algebraic Topology* (Appendix, Theorem A.6, p. 524)][hatcher2022online]. -/
@[instance_reducible]
def circleProd : CWComplex (univ : Set (TopCat.sphere.{u} 1 × X)) where
  cell := CircleProdCell X
  map := circleProdMap
  source_eq n c := by
    rcases c with c | c
    · rfl
    · cases n with
      | zero => exact PEmpty.elim c
      | succ k => rfl
  continuousOn n c := by
    rcases c with c | c
    · exact continuousOn_const.prodMk (continuousOn n c)
    · cases n with
      | zero => exact PEmpty.elim c
      | succ k => exact continuousOn_circleProdTopMap k c
  continuousOn_symm n c := by
    rcases c with c | c
    · exact (continuousOn_symm n c).comp continuous_snd.continuousOn fun _ hp => hp.2
    · cases n with
      | zero => exact PEmpty.elim c
      | succ k =>
        exact ContinuousOn.finCons
          (continuousOn_circleCharInv.comp continuous_fst.continuousOn fun _ hp => hp.1)
          ((continuousOn_symm k c).comp continuous_snd.continuousOn fun _ hp => hp.2)
  pairwiseDisjoint' := by
    rintro ⟨n, c⟩ - ⟨m, d⟩ - hne
    rw [Function.onFun, Set.disjoint_left]
    intro p hp hq
    rcases c with c | c <;> rcases d with d | d
    · obtain ⟨-, h1⟩ := mem_circleProdBottomMap_image_ball hp
      obtain ⟨-, h2⟩ := mem_circleProdBottomMap_image_ball hq
      have hne' : (⟨n, c⟩ : Σ n, cell (univ : Set X) n) ≠ ⟨m, d⟩ := by
        intro h; apply hne; cases h; rfl
      exact Set.disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne hne') h1 h2
    · cases m with
      | zero => exact PEmpty.elim d
      | succ l =>
        exact (mem_circleProdTopMap_image_ball hq).1 (mem_circleProdBottomMap_image_ball hp).1
    · cases n with
      | zero => exact PEmpty.elim c
      | succ k =>
        exact (mem_circleProdTopMap_image_ball hp).1 (mem_circleProdBottomMap_image_ball hq).1
    · cases n with
      | zero => exact PEmpty.elim c
      | succ k =>
        cases m with
        | zero => exact PEmpty.elim d
        | succ l =>
          obtain ⟨-, h1⟩ := mem_circleProdTopMap_image_ball hp
          obtain ⟨-, h2⟩ := mem_circleProdTopMap_image_ball hq
          have hne' : (⟨k, c⟩ : Σ n, cell (univ : Set X) n) ≠ ⟨l, d⟩ := by
            intro h; apply hne; cases h; rfl
          exact Set.disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne hne') h1 h2
  mapsTo' n c := by
    classical
    rcases c with c | c
    · obtain ⟨I, hI⟩ := CWComplex.mapsTo n c
      refine ⟨fun m => (I m).map ⟨Sum.inl, Sum.inl_injective⟩, fun z hz => ?_⟩
      have hmem := hI hz
      simp only [mem_iUnion, exists_prop, mem_image] at hmem ⊢
      obtain ⟨m, hm, j, hj, w, hw, hwz⟩ := hmem
      exact ⟨m, hm, Sum.inl j, Finset.mem_map_of_mem _ hj, w, hw,
        by
          change circleProdBottomMap m j w = circleProdBottomMap n c z
          rw [circleProdBottomMap_apply, circleProdBottomMap_apply, hwz]⟩
    · cases n with
      | zero => exact PEmpty.elim c
      | succ k =>
        change cell (univ : Set X) k at c
        obtain ⟨I, hI⟩ := CWComplex.mapsTo k c
        refine ⟨fun m => bottomCells k c m ∪ liftCells I m, fun z hz => ?_⟩
        have hzc := (mem_closedBall_iff_head_tail z).mp (sphere_subset_closedBall hz)
        simp only [mem_iUnion, exists_prop, mem_image]
        rcases head_or_tail_of_mem_sphere hz with h0 | ht
        · refine ⟨k, Nat.lt_succ_self k, Sum.inl c,
            Finset.mem_union_left _ (inl_mem_bottomCells k c), Fin.tail z, hzc.2, ?_⟩
          change circleProdBottomMap k c (Fin.tail z) = circleProdTopMap k c z
          rw [circleProdBottomMap_apply, circleProdTopMap_apply,
            (circleChar_eq_north_iff hzc.1).mpr h0]
        · have hmem := hI ht
          simp only [mem_iUnion, exists_prop, mem_image] at hmem
          obtain ⟨m, hm, j, hj, w, hw, hwz⟩ := hmem
          refine ⟨m + 1, Nat.succ_lt_succ hm, Sum.inr j,
            Finset.mem_union_right _ (inr_mem_liftCells hj), Fin.cons (z 0) w,
            (cons_mem_closedBall_iff _ _).mpr ⟨hzc.1, hw⟩, ?_⟩
          change circleProdTopMap m j (Fin.cons (z 0) w) = circleProdTopMap k c z
          rw [circleProdTopMap_apply, circleProdTopMap_apply, Fin.cons_zero, Fin.tail_cons, hwz]
  closed' A _ hA := isClosed_of_forall_top A fun k c => hA (k + 1) (Sum.inr c)
  union' := by
    refine eq_univ_of_forall fun ⟨s, x⟩ => ?_
    have hx : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set X) n), closedCell n j := by
      rw [CWComplex.union]; trivial
    simp only [mem_iUnion] at hx ⊢
    obtain ⟨n, j, w, hw, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := exists_circleChar_eq_of_mem_Icc s
    refine ⟨n + 1, Sum.inr j, Fin.cons t w, (cons_mem_closedBall_iff t w).mpr ⟨ht, hw⟩, ?_⟩
    change circleProdTopMap n j (Fin.cons t w) = _
    rw [circleProdTopMap_apply, Fin.cons_zero, Fin.tail_cons]

/-- **The wedge `S¹ ∨ X` is a subcomplex of `S¹ × X`.** For a vertex $x_0$ of $X$, the subset
$S^1\times\{x_0\}\cup\{\text{north}\}\times X$ of $S^1\times X$ is the subcomplex consisting of
the cells $e^0\times e$ for all cells $e$ of $X$ and the cell $e^1\times x_0$.

Source: [A. Hatcher, *Algebraic Topology* (Chapter 0, “Smash Product”, p. 10)][hatcher2022online],
for $X\vee Y\subset X\times Y$ with $x_0$ and $y_0$ $0$-cells; the subcomplex structure is
derived here. -/
def circleWedge (x₀ : X) (c₀ : cell (univ : Set X) 0) (hc₀ : map 0 c₀ ![] = x₀) :
    letI := circleProd (X := X); Subcomplex (univ : Set (TopCat.sphere.{u} 1 × X)) :=
  letI := circleProd (X := X)
  CWComplex.Subcomplex.mk' _ {p | p.2 = x₀ ∨ p.1 = circleNorth} (circleWedgeCells c₀)
    (by
      rintro n ⟨i, hi⟩ p ⟨z, hz, rfl⟩
      rcases i with d | d
      · exact Or.inr rfl
      · obtain ⟨rfl, hd⟩ := eq_of_inr_mem_circleWedgeCells hi
        left
        change map 0 d (Fin.tail z) = x₀
        rw [← hc₀, ← hd, Subsingleton.elim (Fin.tail z) ![]])
    (by
      apply subset_antisymm
      · refine iUnion_subset fun n => iUnion_subset fun ⟨i, hi⟩ => ?_
        rintro p ⟨z, hz, rfl⟩
        rcases i with d | d
        · exact Or.inr rfl
        · obtain ⟨rfl, hd⟩ := eq_of_inr_mem_circleWedgeCells hi
          left
          change map 0 d (Fin.tail z) = x₀
          rw [← hc₀, ← hd, Subsingleton.elim (Fin.tail z) ![]]
      · rintro ⟨s, x⟩ hp
        simp only [mem_iUnion]
        by_cases hs : s = circleNorth
        · subst hs
          have hx : x ∈ ⋃ (n : ℕ) (j : cell (univ : Set X) n), openCell n j := by
            rw [CWComplex.iUnion_openCell_eq_complex]; trivial
          simp only [mem_iUnion] at hx
          obtain ⟨n, j, w, hw, rfl⟩ := hx
          exact ⟨n, ⟨Sum.inl j, inl_mem_circleWedgeCells c₀ j⟩, w, hw, rfl⟩
        · have hx : x = x₀ := hp.resolve_right hs
          subst hx
          obtain ⟨t, ht, rfl⟩ := exists_circleChar_eq hs
          refine ⟨1, ⟨Sum.inr c₀, Or.inr rfl⟩, Fin.cons t ![], ?_, ?_⟩
          · rw [cons_mem_ball_iff]
            exact ⟨ht, by simp⟩
          · change circleProdTopMap 0 c₀ (Fin.cons t ![]) = _
            rw [circleProdTopMap_apply, Fin.cons_zero, ← hc₀, Subsingleton.elim (Fin.tail _) ![]])

theorem mem_circleWedge_iff (x₀ : X) (c₀ : cell (univ : Set X) 0) (hc₀ : map 0 c₀ ![] = x₀)
    (p : TopCat.sphere.{u} 1 × X) :
    p ∈ circleWedge x₀ c₀ hc₀ ↔ p.2 = x₀ ∨ p.1 = circleNorth :=
  Iff.rfl

end Topology.CWComplex
