/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Finset.Union
import Mathlib.Data.Sym.Card

/-!
# Well-separated pair decompositions

A block covers the unordered pairs with one point on each side. A decomposition must cover
all distinct pairs, but different blocks can cover the same pair.

Source: David M. Mount, *CMSC 754: Computational Geometry*, Spring 2020,
[Lecture 16](https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf),
pp. 99–100, “Well Separated Pairs” and “Well Separated Pair Decomposition”.
-/

namespace Cslib.Algorithms.Lean.Geometry

variable {d : ℕ}

/-- For a positive separation factor `s`, two finite point sets are `s`-well separated if and only
if they are disjoint and admit enclosing closed balls of the same nonnegative radius whose gap is
at least `s` times that radius. The bound applies to every pair of points of the balls, not only to
their centers. Mount defines this for a separation factor `s > 0`; here the predicate is false for
`s ≤ 0`. -/
@[expose] public def IsWellSeparatedPair (s : ℝ) (A B : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < s ∧ Disjoint A B ∧ ∃ (a b : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 ≤ r ∧
    (A : Set _) ⊆ Metric.closedBall a r ∧ (B : Set _) ⊆ Metric.closedBall b r ∧
    ∀ x ∈ Metric.closedBall a r, ∀ y ∈ Metric.closedBall b r, s * r ≤ dist x y

variable {s t : ℝ} {P A B : Finset (EuclideanSpace ℝ (Fin d))}

/-- Swapping the two sets preserves their separation certificate. -/
public theorem IsWellSeparatedPair.symm (h : IsWellSeparatedPair s A B) :
    IsWellSeparatedPair s B A := by
  obtain ⟨hs, hd, a, b, r, hr, ha, hb, hgap⟩ := h
  refine ⟨hs, hd.symm, b, a, r, hr, hb, ha, fun x hx y hy => ?_⟩
  simpa only [dist_comm y x] using hgap y hy x hx

/-- A separation certificate remains valid when the positive separation factor decreases. -/
public theorem IsWellSeparatedPair.mono (h : IsWellSeparatedPair s A B) (ht : 0 < t)
    (hts : t ≤ s) : IsWellSeparatedPair t A B := by
  obtain ⟨_, hd, a, b, r, hr, ha, hb, hgap⟩ := h
  exact ⟨ht, hd, a, b, r, hr, ha, hb, fun x hx y hy =>
    (mul_le_mul_of_nonneg_right hts hr).trans (hgap x hx y hy)⟩

/-- Distinct singleton sets are separated at any positive factor, using radius zero. -/
public theorem isWellSeparatedPair_singleton {x y : EuclideanSpace ℝ (Fin d)}
    (hs : 0 < s) (hxy : x ≠ y) : IsWellSeparatedPair s {x} {y} := by
  refine ⟨hs, by simpa using hxy, x, y, 0, le_rfl, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp

/-- The distinct unordered cross-pairs `A ⊗ B`. -/
public noncomputable def crossPairs (A B : Finset (EuclideanSpace ℝ (Fin d))) :=
  ((A ×ˢ B).image Sym2.mk.uncurry).filter (fun q => ¬q.IsDiag)

/-- Membership allows either orientation, but never a repeated endpoint. -/
public theorem mk_mem_crossPairs {x y : EuclideanSpace ℝ (Fin d)} :
    s(x, y) ∈ crossPairs A B ↔ x ≠ y ∧ ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) := by
  simp only [crossPairs, Finset.mem_filter, Finset.mem_image, Prod.exists, Finset.mem_product,
    Function.uncurry_apply_pair, Sym2.eq_iff, Sym2.mk_isDiag_iff]
  grind

/-- The cross-pairs do not depend on an ordering of the two sides. -/
public theorem crossPairs_comm (A B : Finset (EuclideanSpace ℝ (Fin d))) :
    crossPairs A B = crossPairs B A := by
  ext q
  induction q using Sym2.inductionOn with
  | _ x y => simp only [mk_mem_crossPairs, or_comm]

/-- The cross-pairs represented by an unordered block. -/
public noncomputable def blockPairs : Sym2 (Finset (EuclideanSpace ℝ (Fin d))) →
    Finset (Sym2 (EuclideanSpace ℝ (Fin d))) :=
  Sym2.lift ⟨crossPairs, crossPairs_comm⟩

/-- An unordered block represents the cross-pairs of its two sides. -/
@[simp] public theorem blockPairs_mk (A B : Finset (EuclideanSpace ℝ (Fin d))) :
    blockPairs s(A, B) = crossPairs A B := by
  rfl

/-- For a positive separation factor `s`, an `s`-well-separated pair decomposition of `P` is a
finite collection of unordered blocks. The two sides of every block are disjoint, well separated
subsets of `P`. The union of their cross-pairs equals the distinct unordered pairs of `P`; this is
a cover, not necessarily a partition. The size of the decomposition is the number of blocks,
`F.card`. Mount defines this for a separation factor `s > 0`; here the predicate is false for
`s ≤ 0`, even when `F` is empty. -/
@[expose] public def IsWellSeparatedPairDecomposition (s : ℝ)
    (P : Finset (EuclideanSpace ℝ (Fin d)))
    (F : Finset (Sym2 (Finset (EuclideanSpace ℝ (Fin d))))) : Prop :=
  0 < s ∧ (∀ A B, s(A, B) ∈ F → A ⊆ P ∧ B ⊆ P ∧ IsWellSeparatedPair s A B) ∧
    F.biUnion blockPairs = crossPairs P P

variable {F : Finset (Sym2 (Finset (EuclideanSpace ℝ (Fin d))))}

/-- A pointwise criterion: `F` is an `s`-well-separated pair decomposition of `P` if and only if
`0 < s`, every block has two `s`-well-separated sides contained in `P`, and every two distinct
points `x` and `y` of `P` have a block whose first side contains `x` and whose second side contains
`y`. Only the union equality is replaced by the last condition. -/
public theorem isWellSeparatedPairDecomposition_iff :
    IsWellSeparatedPairDecomposition s P F ↔ 0 < s ∧
      (∀ A B, s(A, B) ∈ F → A ⊆ P ∧ B ⊆ P ∧ IsWellSeparatedPair s A B) ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∃ A B, s(A, B) ∈ F ∧ x ∈ A ∧ y ∈ B := by
  constructor
  · rintro ⟨hs, hblocks, hcover⟩
    refine ⟨hs, hblocks, fun x hx y hy hxy => ?_⟩
    have hm := mk_mem_crossPairs.mpr ⟨hxy, Or.inl ⟨hx, hy⟩⟩
    rw [← hcover, Finset.mem_biUnion] at hm
    obtain ⟨q, hq, h⟩ := hm
    induction q using Sym2.inductionOn with
    | _ A B =>
      rcases (mk_mem_crossPairs.mp h).2 with h | h
      · exact ⟨A, B, hq, h⟩
      · exact ⟨B, A, Sym2.eq_swap ▸ hq, h⟩
  · rintro ⟨hs, hblocks, hcover⟩
    refine ⟨hs, hblocks, ?_⟩
    ext q
    induction q using Sym2.inductionOn with
    | _ x y =>
      rw [Finset.mem_biUnion, mk_mem_crossPairs, or_self]
      constructor
      · rintro ⟨b, hb, h⟩
        induction b using Sym2.inductionOn with
        | _ A B =>
          obtain ⟨ha, hb', -⟩ := hblocks A B hb
          obtain ⟨hne, hp | hp⟩ := mk_mem_crossPairs.mp h
          · exact ⟨hne, ha hp.1, hb' hp.2⟩
          · exact ⟨hne, hb' hp.1, ha hp.2⟩
      · rintro ⟨hne, hx, hy⟩
        obtain ⟨A, B, hb, hA, hB⟩ := hcover x hx y hy hne
        exact ⟨s(A, B), hb, mk_mem_crossPairs.mpr ⟨hne, Or.inl ⟨hA, hB⟩⟩⟩

/-- Given a decomposition of `P` and distinct `x, y ∈ P`, there is a block whose first side
contains `x` and whose second side contains `y`, with a separation certificate; uniqueness is not
required. -/
public theorem IsWellSeparatedPairDecomposition.exists_covering_pair
    (h : IsWellSeparatedPairDecomposition s P F) {x y} (hx : x ∈ P) (hy : y ∈ P)
    (hne : x ≠ y) :
    ∃ A B, s(A, B) ∈ F ∧ x ∈ A ∧ y ∈ B ∧ IsWellSeparatedPair s A B := by
  obtain ⟨A, B, hb, ha, hb'⟩ := (isWellSeparatedPairDecomposition_iff.mp h).2.2 x hx y hy hne
  exact ⟨A, B, hb, ha, hb', (h.2.1 A B hb).2.2⟩

/-- An extra valid block preserves a decomposition, even if it repeats some of the coverage. -/
public theorem IsWellSeparatedPairDecomposition.insert (h : IsWellSeparatedPairDecomposition s P F)
    (ha : A ⊆ P) (hb : B ⊆ P) (hab : IsWellSeparatedPair s A B) :
    IsWellSeparatedPairDecomposition s P (insert s(A, B) F) := by
  obtain ⟨hs, hblocks, hcover⟩ := isWellSeparatedPairDecomposition_iff.mp h
  apply isWellSeparatedPairDecomposition_iff.mpr
  refine ⟨hs, ?_, fun x hx y hy hxy => ?_⟩
  · intro U V hUV
    rcases Finset.mem_insert.mp hUV with eq | hmem
    · rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha, hb, hab⟩
      · exact ⟨hb, ha, hab.symm⟩
    · exact hblocks U V hmem
  · obtain ⟨U, V, hUV, hu, hv⟩ := hcover x hx y hy hxy
    exact ⟨U, V, Finset.mem_insert_of_mem hUV, hu, hv⟩

/-- A decomposition stays valid at any smaller positive separation factor. -/
public theorem IsWellSeparatedPairDecomposition.mono (h : IsWellSeparatedPairDecomposition s P F)
    (ht : 0 < t) (hts : t ≤ s) : IsWellSeparatedPairDecomposition t P F := by
  refine ⟨ht, fun U V hUV => ?_, h.2.2⟩
  obtain ⟨hu, hv, hsep⟩ := h.2.1 U V hUV
  exact ⟨hu, hv, hsep.mono ht hts⟩

/-- The canonical cover maps each distinct unordered point pair to its two singleton sides. -/
public noncomputable def singletonPairCover (P : Finset (EuclideanSpace ℝ (Fin d))) :=
  (P.sym2.filter fun q => ¬q.IsDiag).map
    (Function.Embedding.sym2Map ⟨_, Finset.singleton_injective⟩ :
      Sym2 (EuclideanSpace ℝ (Fin d)) ↪ Sym2 (Finset (EuclideanSpace ℝ (Fin d))))

/-- A block belongs to the canonical cover precisely when its sides are singletons of distinct
input points. The witnesses follow the requested orientation of the block. -/
public theorem mk_mem_singletonPairCover : s(A, B) ∈ singletonPairCover P ↔
    ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ A = {x} ∧ B = {y} := by
  unfold singletonPairCover
  rw [Finset.mem_map]
  constructor
  · rintro ⟨q, hq, he⟩
    induction q using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨⟨hx, hy⟩, hne⟩ := (Finset.mem_filter.trans
        (and_congr Finset.mk_mem_sym2_iff (not_congr Sym2.mk_isDiag_iff))).mp hq
      change s({x}, {y}) = s(A, B) at he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, hx, y, hy, hne, rfl, rfl⟩
      · exact ⟨y, hy, x, hx, Ne.symm hne, rfl, rfl⟩
  · rintro ⟨x, hx, y, hy, hne, rfl, rfl⟩
    exact ⟨s(x, y), Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hx, hy⟩, hne⟩, rfl⟩

/-- The singleton blocks give a well-separated pair decomposition for every positive factor. -/
public theorem isWellSeparatedPairDecomposition_singletonPairCover
    (P : Finset (EuclideanSpace ℝ (Fin d))) (hs : 0 < s) :
    IsWellSeparatedPairDecomposition s P (singletonPairCover P) := by
  apply isWellSeparatedPairDecomposition_iff.mpr
  refine ⟨hs, ?_, fun x hx y hy hne => ?_⟩
  · intro A B h
    obtain ⟨x, hx, y, hy, hne, rfl, rfl⟩ := mk_mem_singletonPairCover.mp h
    exact ⟨Finset.singleton_subset_iff.mpr hx, Finset.singleton_subset_iff.mpr hy,
      isWellSeparatedPair_singleton hs hne⟩
  · exact ⟨{x}, {y}, mk_mem_singletonPairCover.mpr ⟨x, hx, y, hy, hne, rfl, rfl⟩,
      Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩

/-- The canonical cover has `P.card.choose 2` blocks, one for each two-element subset of `P`. -/
public theorem card_singletonPairCover (P : Finset (EuclideanSpace ℝ (Fin d))) :
    (singletonPairCover P).card = P.card.choose 2 := by
  rw [singletonPairCover, Finset.card_map, Finset.sym2_eq_image, Sym2.filter_image_mk_not_isDiag,
    Sym2.card_image_offDiag]

/-- With fewer than two input points the canonical cover has no blocks. -/
public theorem singletonPairCover_eq_empty (h : P.card < 2) : singletonPairCover P = ∅ :=
  Finset.card_eq_zero.mp ((card_singletonPairCover P).trans (Nat.choose_eq_zero_of_lt h))

end Cslib.Algorithms.Lean.Geometry
