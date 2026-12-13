/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OnePoint.FourCorners
public import Mathlib.Analysis.Convex.PathConnected

/-! # The four punctured branches at the compactification point -/

@[expose] public noncomputable section
open Set Topology Filter OnePoint
namespace FourCorners

private def sign (b : Bool) : ℝ := if b then 1 else -1
private lemma signed_le (b : Bool) (t : ℝ) : sign b * t ≤ |t| := by
  cases b <;> simp [sign, le_abs_self, neg_le_abs]
private lemma signed_eq_abs (b : Bool) (t : ℝ) (h : 0 < sign b * t) : sign b * t = |t| := by
  cases b <;> simp [sign] at h ⊢ <;> simp [abs_of_pos, abs_of_neg, h]
private lemma recover (b : Bool) (t : ℝ) (h : 0 < sign b * t) : decide (0 < t) = b := by
  cases b <;> simp [sign] at h ⊢ <;> linarith
private lemma sign_decide (t : ℝ) : sign (decide (0 < t)) * t = |t| := by
  by_cases h : 0 < t
  · simp [sign, h, abs_of_pos h]
  · simp [sign, h, abs_of_nonpos (not_lt.mp h)]

/- The label indicates the signs of the horizontal and vertical coordinates, respectively. -/
@[no_expose] def branch (a : ℝ) (s : Bool × Bool) : Set (OnePoint domain) :=
  (↑) '' {x : domain | a < sign s.1 * x.val.val.1 ∧ a < sign s.2 * x.val.val.2}

private lemma branch_coe (a : ℝ) (s : Bool × Bool) (x : domain) :
    (↑x : OnePoint domain) ∈ branch a s ↔
      a < sign s.1 * x.val.val.1 ∧ a < sign s.2 * x.val.val.2 := by
  unfold branch; exact OnePoint.coe_injective.mem_set_image

lemma isOpen_branch (a : ℝ) (s : Bool × Bool) : IsOpen (branch a s) := by
  unfold branch; apply OnePoint.isOpenMap_coe
  change IsOpen ({x : domain | a < sign s.1 * x.val.val.1} ∩ {x | a < sign s.2 * x.val.val.2})
  apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop

private lemma no_infty (a : ℝ) (s : Bool × Bool) : ∞ ∉ branch a s := by
  rintro ⟨y, _, e⟩; exact OnePoint.coe_ne_infty y e

lemma disjoint_branches {a : ℝ} (ha : 0 ≤ a) {s t : Bool × Bool} (hne : s ≠ t) :
    Disjoint (branch a s) (branch a t) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ hy
  obtain ⟨h₁, h₂⟩ := (branch_coe a t x).mp hy
  exact hne (Prod.ext ((recover _ _ (ha.trans_lt hx.1)).symm.trans (recover _ _ (ha.trans_lt h₁)))
    ((recover _ _ (ha.trans_lt hx.2)).symm.trans (recover _ _ (ha.trans_lt h₂))))

lemma union_branches (a : ℝ) : ⋃ s, branch a s = collar a \ {∞} := by
  ext z; induction z using OnePoint.rec with
  | infty => simp [no_infty]
  | coe x =>
    simp only [mem_iUnion, branch_coe, Set.mem_sdiff, mem_singleton_iff, OnePoint.coe_ne_infty,
      not_false_eq_true, and_true]
    change (∃ s : Bool × Bool, _ ∧ _) ↔ a < min |x.val.val.1| |x.val.val.2|
    rw [lt_min_iff]; constructor
    · rintro ⟨s, hx, hy⟩; exact ⟨hx.trans_le (signed_le _ _), hy.trans_le (signed_le _ _)⟩
    · rintro ⟨hx, hy⟩; exact ⟨(decide (0 < x.val.val.1), decide (0 < x.val.val.2)),
        (sign_decide _).symm ▸ hx, (sign_decide _).symm ▸ hy⟩

private def region (a : ℝ) (s : Bool × Bool) : Set (ℝ × ℝ) := square ∩
  ({p | a < sign s.1 * p.1} ∩ {p | a < sign s.2 * p.2} ∩ {p | sign s.1 * p.1 + sign s.2 * p.2 < 2})

private lemma convex_region (a : ℝ) (s : Bool × Bool) : Convex ℝ (region a s) := by
  let x := sign s.1 • LinearMap.fst ℝ ℝ ℝ
  let y := sign s.2 • LinearMap.snd ℝ ℝ ℝ
  have sq : Convex ℝ square := by
    have e : square = Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
      ext ⟨u, v⟩; simp only [square, mem_Icc, Prod.le_def, mem_prod]; tauto
    rw [e]; exact (convex_Icc _ _).prod (convex_Icc _ _)
  exact sq.inter (((convex_halfSpace_gt x.isLinear a).inter
    (convex_halfSpace_gt y.isLinear a)).inter (convex_halfSpace_lt (x + y).isLinear 2))

private lemma nonempty_region {a : ℝ} (ha : 0 < a) (ha' : a < 1) (s : Bool × Bool) :
    (region a s).Nonempty := by
  let t := (1 + a) / 2
  refine ⟨(sign s.1 * t, sign s.2 * t), ?_⟩
  obtain ⟨b, c⟩ := s; cases b <;> cases c <;>
    simp only [region, square, Set.mem_inter_iff, Set.mem_Icc, Prod.le_def, sign,
      mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul, neg_neg, t] <;>
    constructor <;> constructor <;> first | constructor <;> linarith | linarith

private lemma region_image {a : ℝ} (ha : 0 ≤ a) (s : Bool × Bool) :
    collapse '' (Subtype.val ⁻¹' region a s) = branch a s := by
  ext z; constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨_, ⟨hx, hy⟩, hsum⟩ := hp
    change sign s.1 * p.val.1 + sign s.2 * p.val.2 < 2 at hsum
    have mem : p ∈ domain := by
      by_contra hn
      obtain ⟨ex, ey⟩ := (not_mem_domain p).mp hn
      rw [signed_eq_abs _ _ (ha.trans_lt hx), signed_eq_abs _ _ (ha.trans_lt hy), ex, ey] at hsum
      linarith
    rw [collapse_finite ⟨p, mem⟩]; exact (branch_coe _ _ _).mpr ⟨hx, hy⟩
  · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
    refine ⟨x.val, ⟨x.val.property, ⟨hx, hy⟩, ?_⟩, collapse_finite x⟩
    have h := x.property
    change min |x.val.val.1| |x.val.val.2| < 1 at h
    obtain ⟨bx, by'⟩ := abs_bounds x.val
    have ex := signed_le s.1 x.val.val.1; have ey := signed_le s.2 x.val.val.2
    change sign s.1 * x.val.val.1 + sign s.2 * x.val.val.2 < 2
    rcases min_lt_iff.mp h with h | h <;> linarith

lemma pathConnected_branch {a : ℝ} (ha : 0 < a) (ha' : a < 1) (s : Bool × Bool) :
    IsPathConnected (branch a s) := by
  rw [← region_image ha.le s]
  exact (((convex_region a s).isPathConnected (nonempty_region ha ha' s)).preimage_coe
    (fun _ h => h.1)).image collapse.continuous

/-- **Deleting infinity from a corner collar leaves four labeled path components.**
Compactify the square $[-1,1]^2$ without its vertices by a single point at infinity. In the
neighborhood consisting of that point and $|x|>a$, $|y|>a$, where $0<a<1$, delete infinity.
There are exactly four path components, one for each pair of coordinate signs. The component
of any finite point in this punctured collar consists of the points with its sign pair.

Source: Derived here for the square in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.5x(2), p. 102, which asks for the compactification itself. -/
theorem component_branch {a : ℝ} (ha : 0 < a) (ha' : a < 1) {s : Bool × Bool}
    {z : OnePoint domain} (hz : z ∈ branch a s) :
    pathComponentIn (collar a \ {∞}) z = branch a s := by
  have sub (t : Bool × Bool) : branch a t ⊆ collar a \ {∞} := union_branches a ▸ subset_iUnion _ t
  apply le_antisymm _ ((pathConnected_branch ha ha' s).subset_pathComponentIn hz (sub s))
  let other := ⋃ t ∈ ({s} : Set (Bool × Bool))ᶜ, branch a t
  have op : IsOpen other := isOpen_iUnion fun t => isOpen_iUnion fun _ => isOpen_branch a t
  have hc := (isPathConnected_pathComponentIn (sub s hz)).isConnected.isPreconnected
  apply hc.subset_left_of_subset_union
    (isOpen_branch a s) op ?_ ?_ ⟨z, mem_pathComponentIn_self (sub s hz), hz⟩
  · apply Set.disjoint_left.mpr; intro p hp hother
    obtain ⟨t, ht, ht'⟩ := mem_iUnion₂.mp hother
    exact (Set.disjoint_left.mp (disjoint_branches ha.le (Ne.symm ht))) hp ht'
  · intro p hp; have h := pathComponentIn_subset hp
    rw [← union_branches] at h; obtain ⟨t, ht⟩ := mem_iUnion.mp h
    by_cases e : t = s
    · exact Or.inl (e ▸ ht)
    · exact Or.inr (mem_iUnion₂.mpr ⟨t, e, ht⟩)

/-- **Every neighborhood of the glued corner meets all four branches.**
In the square with the four vertices identified to one point, fix $0<a<1$. Every neighborhood
of that point intersects each of the four signed branches of the punctured $a$-collar. The
neighborhood itself need not be a collar or have exactly four components after puncturing.

Source: Derived here from the model for O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.5x(2), p. 102. -/
theorem meets_branches {U : Set (OnePoint domain)} (hU : U ∈ 𝓝 ∞) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) (s : Bool × Bool) : (U ∩ branch a s).Nonempty := by
  obtain ⟨b, hb, sub⟩ := basis.mem_iff.mp hU
  have hc := pathConnected_branch (ha.trans_le (le_max_left a b)) (max_lt ha' hb.2) s
  obtain ⟨z, hz⟩ := hc.nonempty
  obtain ⟨x, hx, rfl⟩ := hz
  have xb := (le_max_right a b).trans_lt (hx.1.trans_le (signed_le _ _))
  have yb := (le_max_right a b).trans_lt (hx.2.trans_le (signed_le _ _))
  exact ⟨_, sub (show b < min _ _ from lt_min xb yb), (branch_coe _ _ _).mpr
      ⟨(le_max_left _ _).trans_lt hx.1, (le_max_left _ _).trans_lt hx.2⟩⟩

lemma mem_branch_finite (a : ℝ) (s : Bool × Bool) (x : domain) :
    (x : OnePoint domain) ∈ branch a s ↔
      (if s.1 then a < x.val.val.1 else x.val.val.1 < -a) ∧
      (if s.2 then a < x.val.val.2 else x.val.val.2 < -a) := by
  rw [branch_coe]; obtain ⟨b, c⟩ := s; cases b <;> cases c <;>
    simp only [Bool.false_eq_true, ↓reduceIte, sign, neg_one_mul, one_mul] <;> grind

lemma component_count {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    Nat.card (pathComponentIn (collar a \ {∞}) '' (collar a \ {∞})) = 4 := by
  have eq : pathComponentIn (collar a \ {∞}) '' (collar a \ {∞}) = range (branch a) := by
    ext V; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← union_branches] at hx; obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact ⟨s, (component_branch ha ha' hs).symm⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨x, hx⟩ := (pathConnected_branch ha ha' s).nonempty
      exact ⟨x, union_branches a ▸ mem_iUnion.mpr ⟨s, hx⟩, component_branch ha ha' hx⟩
  have inj : Function.Injective (branch a) := by
    intro s t h; by_contra hn
    obtain ⟨x, hx⟩ := (pathConnected_branch ha ha' s).nonempty
    exact Set.disjoint_left.mp (disjoint_branches ha.le hn) hx (h ▸ hx)
  rw [eq, Nat.card_range_of_injective inj, Nat.card_eq_fintype_card]; decide

end FourCorners
