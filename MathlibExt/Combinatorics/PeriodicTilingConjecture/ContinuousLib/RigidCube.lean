/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.ContinuousLib.TilingSet

/-!
# A rigid version of the unit cube

We build a measurable set `rigidCube ⊆ ℝ^d` that plays the role of the rigid cube `R_d` of
Lemma 2.2 in R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*,
Ann. of Math. 200 (2024). It is the half-open unit cube `[0, 1)^d` from which `2d` small cubic
holes near the centre are removed; the hole indexed by `(j, b)` is moved by the unit vector
`± e_j` (the sign given by `b`), so that it becomes a key sitting in the corresponding hole of
the neighbouring cube. Since the holes are moved by integer vectors, `rigidCube` is still an
exact fundamental domain of `ℤ^d`.

This file contains the construction and its elementary geometry: the fundamental-domain
property (`exists_mem_vadd_rigidCube`, `eq_of_mem_vadd_rigidCube`), measurability, boundedness
and positivity of measure. The rigidity argument is in
`MathlibExt.Combinatorics.PeriodicTilingConjecture.ContinuousLib.Rigidity`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.ContinuousLib

open Set Bornology MeasureTheory
open scoped Pointwise

variable {d : ℕ}

/-- The coordinatewise embedding `ℤ^d → ℝ^d`. -/
noncomputable def zcast : (Fin d → ℤ) →+ (Fin d → ℝ) := (Int.castAddHom ℝ).compLeft (Fin d)

/-- The coordinates of `zcast m` are the coordinates of `m`, cast to `ℝ`. -/
@[simp]
theorem zcast_apply (m : Fin d → ℤ) (j : Fin d) : zcast m j = (m j : ℝ) := rfl

/-- The embedding `ℤ^d → ℝ^d` is injective. -/
theorem zcast_injective : Function.Injective (zcast (d := d)) := fun m m' h =>
  funext fun j => by simpa using congrFun h j

/-- The half-open box `∏ j, [a j, a j + w)`. -/
def box (a : Fin d → ℝ) (w : ℝ) : Set (Fin d → ℝ) := univ.pi fun j => Ico (a j) (a j + w)

/-- Membership in a box, coordinate by coordinate. -/
theorem mem_box {a x : Fin d → ℝ} {w : ℝ} : x ∈ box a w ↔ ∀ j, a j ≤ x j ∧ x j < a j + w := by
  simp [box]

/-- Boxes are measurable. -/
theorem measurableSet_box (a : Fin d → ℝ) (w : ℝ) : MeasurableSet (box a w) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- A box of side `w` has Lebesgue measure `w ^ d`. -/
theorem volume_box (a : Fin d → ℝ) (w : ℝ) : volume (box a w) = ENNReal.ofReal w ^ d := by
  rw [box, Real.volume_pi_Ico]
  simp

/-- Translating a box moves its lower corner. -/
theorem vadd_box (v a : Fin d → ℝ) (w : ℝ) : v +ᵥ box a w = box (v + a) w := by
  ext x
  rw [mem_vadd_iff_sub_mem, mem_box, mem_box]
  simp only [Pi.sub_apply, Pi.add_apply]
  refine forall_congr' fun j => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Boxes are bounded. -/
theorem isBounded_box (a : Fin d → ℝ) (w : ℝ) : IsBounded (box a w) :=
  (Metric.isBounded_Icc a (a + fun _ => w)).subset fun x hx => by
    rw [mem_box] at hx
    exact ⟨fun j => (hx j).1, fun j => (hx j).2.le⟩

/-- The half-open unit cube `[0, 1)^d`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := box 0 1

/-- Membership in the unit cube, coordinate by coordinate. -/
theorem mem_unitCube {x : Fin d → ℝ} : x ∈ unitCube d ↔ ∀ j, 0 ≤ x j ∧ x j < 1 := by
  simp [unitCube, mem_box]

/-- Two points of the unit cube that differ by an integer vector are equal. -/
theorem eq_zero_of_sub_eq_zcast {y y' : Fin d → ℝ} {p : Fin d → ℤ} (hy : y ∈ unitCube d)
    (hy' : y' ∈ unitCube d) (h : y - y' = zcast p) : p = 0 := by
  rw [mem_unitCube] at hy hy'
  funext j
  have hj := congrFun h j
  simp only [Pi.sub_apply, zcast_apply] at hj
  have h1 : (p j : ℝ) < 1 := by linarith [(hy j).2, (hy' j).1]
  have h2 : (-1 : ℝ) < p j := by linarith [(hy j).1, (hy' j).2]
  have h1' : p j < 1 := by exact_mod_cast h1
  have h2' : -1 < p j := by exact_mod_cast h2
  simp only [Pi.zero_apply]
  omega

/-- Every point of `ℝ^d` is the sum of an integer vector and a point of the unit cube. -/
theorem sub_floor_mem_unitCube (x : Fin d → ℝ) :
    x - zcast (fun j => ⌊x j⌋) ∈ unitCube d := by
  rw [mem_unitCube]
  intro j
  simp only [Pi.sub_apply, zcast_apply]
  exact ⟨by linarith [Int.floor_le (x j)], by linarith [Int.lt_floor_add_one (x j)]⟩

/-- The side length of the holes of the rigid cube. -/
noncomputable def holeSide (d : ℕ) : ℝ := 1 / (64 * d)

/-- The holes have positive side length. -/
theorem holeSide_pos (hd : 0 < d) : 0 < holeSide d := by
  unfold holeSide
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

/-- The holes have side length at most `1/64`. -/
theorem holeSide_le (hd : 0 < d) : holeSide d ≤ 1 / 64 := by
  unfold holeSide
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The sign `± 1` attached to a boolean. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- The integer vector `± e_j` by which the hole indexed by `(j, b)` is moved. -/
def shiftVec (i : Fin d × Bool) : Fin d → ℤ := Pi.single i.1 (sgn i.2)

/-- The lower corner of the hole indexed by `i = (j, b)`: the centre `(1/2, …, 1/2)` moved by
`∓ e_j / 8`. -/
noncomputable def corner (i : Fin d × Bool) : Fin d → ℝ :=
  fun m => 1 / 2 - if m = i.1 then (sgn i.2 : ℝ) / 8 else 0

/-- The hole indexed by `i`, a small cube near the centre of the unit cube. -/
noncomputable def hole (i : Fin d × Bool) : Set (Fin d → ℝ) := box (corner i) (holeSide d)

/-- A box around the hole indexed by `k`, of three times its side, used as a margin. -/
noncomputable def margin (k : Fin d × Bool) : Set (Fin d → ℝ) :=
  box (fun m => corner k m - holeSide d) (3 * holeSide d)

/-- The sign of a boolean is `1` or `-1`. -/
theorem sgn_cases (b : Bool) : (sgn b : ℝ) = 1 ∨ (sgn b : ℝ) = -1 := by
  cases b <;> simp [sgn]

/-- The coordinates of the lower corner of a hole lie in `[3/8, 5/8]`. -/
theorem corner_bounds (i : Fin d × Bool) (m : Fin d) :
    3 / 8 ≤ corner i m ∧ corner i m ≤ 5 / 8 := by
  unfold corner
  split_ifs
  · rcases sgn_cases i.2 with h | h <;> rw [h] <;> norm_num
  · norm_num

/-- The coordinates of points of a margin lie in `[1/4, 3/4)`. -/
theorem margin_bounds {k : Fin d × Bool} {x : Fin d → ℝ} (hx : x ∈ margin k) (j : Fin d) :
    1 / 4 ≤ x j ∧ x j < 3 / 4 := by
  have hd : 0 < d := k.1.pos
  have hs := holeSide_le hd
  have hs0 := holeSide_pos hd
  rw [margin, mem_box] at hx
  have := corner_bounds k j
  constructor <;> linarith [(hx j).1, (hx j).2]

/-- A hole lies inside its margin. -/
theorem hole_subset_margin (k : Fin d × Bool) : hole k ⊆ margin k := by
  intro x hx
  have hs0 := holeSide_pos k.1.pos
  rw [hole, mem_box] at hx
  rw [margin, mem_box]
  intro j
  constructor <;> linarith [(hx j).1, (hx j).2]

/-- A margin lies inside the unit cube. -/
theorem margin_subset_unitCube (k : Fin d × Bool) : margin k ⊆ unitCube d := fun x hx =>
  mem_unitCube.mpr fun j => by
    have := margin_bounds hx j
    constructor <;> linarith

/-- A hole lies inside the unit cube. -/
theorem hole_subset_unitCube (k : Fin d × Bool) : hole k ⊆ unitCube d :=
  (hole_subset_margin k).trans (margin_subset_unitCube k)

/-- Distinct holes have lower corners at sup-distance at least `1/8`. -/
theorem exists_corner_sep {i k : Fin d × Bool} (hik : i ≠ k) :
    ∃ j, 1 / 8 ≤ |corner k j - corner i j| := by
  obtain ⟨j₁, b₁⟩ := i
  obtain ⟨j₂, b₂⟩ := k
  by_cases hj : j₁ = j₂
  · subst hj
    have hb : b₁ ≠ b₂ := fun hb => hik (by rw [hb])
    refine ⟨j₁, ?_⟩
    simp only [corner]
    cases b₁ <;> cases b₂ <;> simp_all [sgn] <;> norm_num [abs_of_nonneg, abs_of_nonpos]
  · refine ⟨j₁, ?_⟩
    simp only [corner, hj, ite_false]
    rcases sgn_cases b₁ with h | h <;> rw [h] <;> norm_num [abs_of_nonneg, abs_of_nonpos]

/-- The margin of the hole `k` does not meet any other hole. -/
theorem not_mem_hole_of_mem_margin {i k : Fin d × Bool} (hik : i ≠ k) {x : Fin d → ℝ}
    (hx : x ∈ margin k) : x ∉ hole i := by
  intro hxi
  have hd : 0 < d := k.1.pos
  have hs := holeSide_le hd
  obtain ⟨j, hj⟩ := exists_corner_sep hik
  rw [margin, mem_box] at hx
  rw [hole, mem_box] at hxi
  have h1 := hx j
  have h2 := hxi j
  have := le_abs.mp hj
  rcases this with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Distinct holes are disjoint. -/
theorem hole_disjoint {i k : Fin d × Bool} (hik : i ≠ k) : Disjoint (hole k) (hole i) :=
  Set.disjoint_left.mpr fun _ hx => not_mem_hole_of_mem_margin hik (hole_subset_margin k hx)

/-- The unit cube with all holes removed. -/
noncomputable def body (d : ℕ) : Set (Fin d → ℝ) := unitCube d \ ⋃ i, hole i

/-- The key indexed by `i`: the hole `i` moved by the integer vector `shiftVec i`. -/
noncomputable def key (i : Fin d × Bool) : Set (Fin d → ℝ) := zcast (shiftVec i) +ᵥ hole i

/-- **The rigid cube.** The unit cube with its `2d` holes removed and the corresponding keys
added: a version of the rigid cube `R_d` of Greenfeld–Tao, Lemma 2.2. -/
noncomputable def rigidCube (d : ℕ) : Set (Fin d → ℝ) := body d ∪ ⋃ i, key i

/-- A point lies in the rigid cube if it lies in the body or if moving it back by the
shift of some key puts it in the corresponding hole. -/
theorem mem_rigidCube {y : Fin d → ℝ} :
    y ∈ rigidCube d ↔ y ∈ body d ∨ ∃ i, y - zcast (shiftVec i) ∈ hole i := by
  simp [rigidCube, key, mem_vadd_iff_sub_mem]

/-- A key is a box of the same side as the holes. -/
theorem key_eq_box (i : Fin d × Bool) :
    key i = box (zcast (shiftVec i) + corner i) (holeSide d) := by
  rw [key, hole, vadd_box]

/-- A key lies outside the unit cube. -/
theorem not_mem_unitCube_of_mem_key {i : Fin d × Bool} {y : Fin d → ℝ} (hy : y ∈ key i) :
    y ∉ unitCube d := by
  rw [key, mem_vadd_iff_sub_mem] at hy
  intro hyc
  have h1 := margin_bounds (hole_subset_margin i hy) i.1
  have h2 := (mem_unitCube.mp hyc) i.1
  simp only [Pi.sub_apply, zcast_apply, shiftVec, Pi.single_eq_same] at h1
  rcases sgn_cases i.2 with h | h <;> rw [h] at h1 <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The holes are not covered by the rigid cube itself. -/
theorem rigidCube_inter_hole (k : Fin d × Bool) : rigidCube d ∩ hole k = ∅ := by
  ext y
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hy hyk
  rcases (show y ∈ body d ∨ ∃ i, y ∈ key i by simpa [rigidCube] using hy) with hb | ⟨i, hi⟩
  · exact hb.2 (mem_iUnion.mpr ⟨k, hyk⟩)
  · exact not_mem_unitCube_of_mem_key hi (hole_subset_unitCube k hyk)

/-- The body lies in the rigid cube. -/
theorem body_subset_rigidCube : (body d : Set (Fin d → ℝ)) ⊆ rigidCube d :=
  subset_union_left

/-- Every key lies in the rigid cube. -/
theorem key_subset_rigidCube (i : Fin d × Bool) : key i ⊆ rigidCube d :=
  (subset_iUnion (key) i).trans subset_union_right

/-- The rigid cube is measurable. -/
theorem measurableSet_rigidCube : MeasurableSet (rigidCube d : Set (Fin d → ℝ)) := by
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun i => ?_)
  · exact (measurableSet_box _ _).diff (MeasurableSet.iUnion fun i => measurableSet_box _ _)
  · exact (measurableSet_box _ _).const_vadd _

/-- The rigid cube lies in the box `[-1, 2)^d`. -/
theorem rigidCube_subset_box : (rigidCube d : Set (Fin d → ℝ)) ⊆ box (fun _ => -1) 3 := by
  intro y hy
  rw [mem_box]
  intro j
  rcases mem_rigidCube.mp hy with hb | ⟨i, hi⟩
  · have := (mem_unitCube.mp hb.1) j
    constructor <;> linarith [this.1, this.2]
  · have h1 := margin_bounds (hole_subset_margin i hi) j
    simp only [Pi.sub_apply, zcast_apply] at h1
    have h2 : |((shiftVec i j : ℤ) : ℝ)| ≤ 1 := by
      unfold shiftVec
      by_cases hj : j = i.1
      · subst hj
        rw [Pi.single_eq_same]
        rcases sgn_cases i.2 with h | h <;> rw [h] <;> norm_num
      · rw [Pi.single_eq_of_ne hj]
        simp
    rw [abs_le] at h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The rigid cube is bounded. -/
theorem isBounded_rigidCube : IsBounded (rigidCube d : Set (Fin d → ℝ)) :=
  (isBounded_box _ _).subset rigidCube_subset_box

/-- Every point of `ℝ^d` lies in an integer translate of the rigid cube. -/
theorem exists_mem_vadd_rigidCube (x : Fin d → ℝ) :
    ∃ m : Fin d → ℤ, x ∈ zcast m +ᵥ rigidCube d := by
  set n : Fin d → ℤ := fun j => ⌊x j⌋
  have hq := sub_floor_mem_unitCube x
  by_cases hk : ∃ k, x - zcast n ∈ hole k
  · obtain ⟨k, hk⟩ := hk
    refine ⟨n - shiftVec k, ?_⟩
    rw [mem_vadd_iff_sub_mem, mem_rigidCube]
    refine Or.inr ⟨k, ?_⟩
    rwa [map_sub, sub_sub, sub_add_cancel]
  · push Not at hk
    refine ⟨n, ?_⟩
    rw [mem_vadd_iff_sub_mem, mem_rigidCube]
    exact Or.inl ⟨hq, by simpa using hk⟩

/-- The integer translates of the rigid cube are pairwise disjoint. -/
theorem eq_of_mem_vadd_rigidCube {x : Fin d → ℝ} {m m' : Fin d → ℤ}
    (h : x ∈ zcast m +ᵥ rigidCube d) (h' : x ∈ zcast m' +ᵥ rigidCube d) : m = m' := by
  have key : ∀ (y y' : Fin d → ℝ) (p : Fin d → ℤ), y ∈ unitCube d → y' ∈ unitCube d →
      y - y' = zcast p → y = y' := by
    intro y y' p hy hy' hp
    have h0 := eq_zero_of_sub_eq_zcast hy hy' hp
    rw [h0, map_zero, sub_eq_zero] at hp
    exact hp
  rw [mem_vadd_iff_sub_mem, mem_rigidCube] at h h'
  rcases h with hb | ⟨i, hi⟩ <;> rcases h' with hb' | ⟨i', hi'⟩
  · have := key _ _ (m' - m) hb.1 hb'.1 (by rw [map_sub]; abel)
    exact zcast_injective (sub_right_injective this)
  · have := key _ _ (m' + shiftVec i' - m) hb.1 (hole_subset_unitCube i' hi')
      (by simp only [map_sub, map_add]; abel)
    exact absurd (mem_iUnion.mpr ⟨i', this ▸ hi'⟩) hb.2
  · have := key _ _ (m + shiftVec i - m') hb'.1 (hole_subset_unitCube i hi)
      (by simp only [map_sub, map_add]; abel)
    exact absurd (mem_iUnion.mpr ⟨i, this ▸ hi⟩) hb'.2
  · have h0 := key _ _ (m' + shiftVec i' - m - shiftVec i) (hole_subset_unitCube i hi)
      (hole_subset_unitCube i' hi') (by simp only [map_sub, map_add]; abel)
    have hii : i = i' := by
      by_contra hne
      exact Set.disjoint_left.mp (hole_disjoint hne) (h0 ▸ hi') hi
    subst hii
    exact zcast_injective (sub_right_injective (sub_left_injective h0))

/-- The rigid cube has positive Lebesgue measure. -/
theorem volume_rigidCube_ne_zero : volume (rigidCube d : Set (Fin d → ℝ)) ≠ 0 := by
  intro h0
  have huniv : (univ : Set (Fin d → ℝ)) ⊆ ⋃ m : Fin d → ℤ, zcast m +ᵥ rigidCube d :=
    fun x _ => mem_iUnion.mpr (exists_mem_vadd_rigidCube x)
  have : volume (univ : Set (Fin d → ℝ)) = 0 :=
    measure_mono_null huniv (measure_iUnion_null fun m => by rw [volume_vadd, h0])
  exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne volume)) this

end MathlibExt.Combinatorics.PeriodicTiling.ContinuousLib
