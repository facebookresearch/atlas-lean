/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Integration.RiemannPartition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tagged sums for the diagonal of a square

On the square grid obtained by using the same finite interval partition on both axes, a tag
may lie on the diagonal not only in a diagonal cell, but also at a corner of either neighboring
cell. These choices are independent. This gives the complete set of attainable sums, a mesh
bound, and an exact count on equally spaced grids.
-/

public section

open Set MathlibExt.Analysis.Integration

namespace DiagonalTagSums

variable {a b : ℝ} (P : Partition a b)

local notation "J" => (fun i : Fin (Partition.n P) =>
  Icc (Partition.points P (Fin.castSucc i)) (Partition.points P (Fin.succ i)))
local notation "width" => (fun i : Fin (Partition.n P) =>
  Partition.points P (Fin.succ i) - Partition.points P (Fin.castSucc i))

/-- **Attainable diagonal-indicator sums on a square product grid.**
Partition $[a,b]$ into $N$ intervals and use the same partition on both axes of $[a,b]^2$.
Choose one tag independently in each closed rectangular cell. The set of tagged sums for the
indicator of $x=y$ consists of the sums of the areas of those cells whose chosen tag lies on
the diagonal.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.1, Exercise
10.1.11(a), p. 102, asks for the Riemann integral of the diagonal indicator on the unit square.
The set of all sums on one fixed matching grid is considered here. -/
noncomputable def values : Set ℝ :=
  {v | ∃ τ : Fin P.n × Fin P.n → ℝ × ℝ, (∀ p, τ p ∈ J p.1 ×ˢ J p.2) ∧
    (∑ p, if (τ p).1 = (τ p).2 then width p.1 * width p.2 else 0) = v}

private def band (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1.val ≤ p.2.val + 1 ∧ p.2.val ≤ p.1.val + 1

private theorem mem_band {n : ℕ} (p : Fin n × Fin n) :
    p ∈ band n ↔ p.1.val ≤ p.2.val + 1 ∧ p.2.val ≤ p.1.val + 1 := by simp [band]

private theorem hit_iff (i j : Fin P.n) : (J i ∩ J j).Nonempty ↔ (i, j) ∈ band P.n := by
  rw [mem_band]; constructor
  · rintro ⟨t, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨P.ordered.le_iff_le.mp (h1.trans h4), P.ordered.le_iff_le.mp (h3.trans h2)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨max (P.points i.castSucc) (P.points j.castSucc),
      ⟨le_max_left .., max_le (P.ordered.monotone (Fin.castSucc_le_succ i))
        (P.ordered.monotone (show j.castSucc ≤ i.succ from h2))⟩, le_max_right ..,
      max_le (P.ordered.monotone (show i.castSucc ≤ j.succ from h1))
        (P.ordered.monotone (Fin.castSucc_le_succ j))⟩

private theorem miss (i j : Fin P.n) : ∃ t ∈ J i ×ˢ J j, t.1 ≠ t.2 := by
  have h1 := P.ordered (Fin.castSucc_lt_succ (i := i))
  have h2 := P.ordered (Fin.castSucc_lt_succ (i := j))
  by_cases he : P.points i.castSucc = P.points j.castSucc
  · exact ⟨(P.points i.castSucc, P.points j.succ), ⟨⟨le_rfl, h1.le⟩, h2.le, le_rfl⟩,
      he.trans_lt h2 |>.ne⟩
  · exact ⟨(P.points i.castSucc, P.points j.castSucc), ⟨⟨le_rfl, h1.le⟩, le_rfl, h2.le⟩, he⟩

/-- **All subset sums of the three diagonal bands are realized by tags.**
Use the same finite partition of $[a,b]$ on both axes and write $w_i$ for its successive
interval lengths. A number $v$ occurs as a tagged sum for the diagonal indicator if and only
if $v=\sum_{(i,j)\in A}w_i w_j$ for some subset $A$ of the cells with $|i-j|\le1$.
Tags may lie on cell boundaries, and each cell chooses its own tag.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.1, Exercise
10.1.11(a), p. 102, poses the integrability problem on the unit square. This exact description
of the finite-grid sums is derived here. -/
theorem mem_values_iff (v : ℝ) : v ∈ values P ↔
    ∃ A : Finset (Fin P.n × Fin P.n),
      (∀ p ∈ A, p.1.val ≤ p.2.val + 1 ∧ p.2.val ≤ p.1.val + 1) ∧
      ∑ p ∈ A, width p.1 * width p.2 = v := by
  classical
  constructor
  · rintro ⟨τ, ht, rfl⟩
    refine ⟨Finset.univ.filter (fun p => (τ p).1 = (τ p).2), ?_, Finset.sum_filter ..⟩
    intro p hp
    have he := (Finset.mem_filter.mp hp).2
    exact (mem_band p).mp ((hit_iff P p.1 p.2).mp
      ⟨(τ p).1, (ht p).1, he ▸ (ht p).2⟩)
  · rintro ⟨A, ha, rfl⟩
    have chooseTag (p : Fin P.n × Fin P.n) :
        ∃ t ∈ J p.1 ×ˢ J p.2, t.1 = t.2 ↔ p ∈ A := by
      by_cases h : p ∈ A
      · obtain ⟨x, hx, hy⟩ := (hit_iff P p.1 p.2).mpr ((mem_band p).mpr (ha p h))
        exact ⟨(x, x), ⟨hx, hy⟩, iff_of_true rfl h⟩
      · obtain ⟨t, ht, he⟩ := miss P p.1 p.2
        exact ⟨t, ht, iff_of_false he h⟩
    choose τ ht he using chooseTag
    refine ⟨τ, ht, ?_⟩; simp_rw [he]; rw [← Finset.sum_filter]; simp

private theorem row_card {n : ℕ} (A : Finset (Fin n × Fin n)) (hA : A ⊆ band n) (i : Fin n) :
    (Finset.univ.filter fun j => (i, j) ∈ A).card ≤ 3 := by
  let B := Finset.Icc (i.val - 1) (i.val + 1)
  have h := Finset.card_le_card_of_injOn (t := B) Fin.val (s := Finset.univ.filter
    (fun j => (i, j) ∈ A)) (by
      intro j hj; have ht := (mem_band _).mp (hA (Finset.mem_filter.mp hj).2)
      apply Finset.mem_Icc.mpr; dsimp only at ht; omega) Fin.val_injective.injOn
  apply h.trans; dsimp only [B]; rw [Nat.card_Icc]; omega

/-- **Mesh bound for diagonal-indicator sums on a matching grid.**
If $v$ is any tagged sum of the diagonal indicator on $[a,b]^2$ using the same partition on
both axes, with mesh $h$ (the largest interval length), then $0\le v\le 3h(b-a)$.
The estimate applies to arbitrary interval widths and to tags at shared corners.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.1, Exercise
10.1.11(a), p. 102. The exercise asks for the integral, not a finite-mesh error bound; the
estimate for this class of grids is derived here. -/
theorem mesh_bound {v : ℝ} (hv : v ∈ values P) : 0 ≤ v ∧ v ≤ 3 * P.mesh * (b - a) := by
  classical
  obtain ⟨A, ha, rfl⟩ := (mem_values_iff P v).mp hv
  have hw (i : Fin P.n) : 0 ≤ width i := P.succ_sub_castSucc_nonneg i
  refine ⟨Finset.sum_nonneg (fun p _ => mul_nonneg (hw p.1) (hw p.2)), ?_⟩
  have row (i : Fin P.n) : (∑ j, if (i, j) ∈ A then width i * width j else 0) ≤
      3 * P.mesh * width i := by
    rw [← Finset.sum_filter]
    have hc := row_card A (fun p hp => (mem_band p).mpr (ha p hp)) i
    have H := Finset.sum_le_card_nsmul (Finset.univ.filter fun j => (i, j) ∈ A)
      (fun j => width i * width j) (width i * P.mesh) (fun j _ =>
        mul_le_mul_of_nonneg_left (P.le_mesh j) (hw i))
    rw [nsmul_eq_mul] at H
    have hm := (hw i).trans (P.le_mesh i)
    have hcard : ((Finset.univ.filter fun j => (i, j) ∈ A).card : ℝ) ≤ 3 := by exact_mod_cast hc
    calc
      _ ≤ _ := H
      _ ≤ 3 * (width i * P.mesh) := mul_le_mul_of_nonneg_right hcard (mul_nonneg (hw i) hm)
      _ = 3 * P.mesh * width i := by ring
  calc
    _ = ∑ p : Fin P.n × Fin P.n, if p ∈ A then width p.1 * width p.2 else 0 := by
      rw [← Finset.sum_filter]; simp
    _ ≤ ∑ i, 3 * P.mesh * width i := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_le_sum fun i _ => row i
    _ = _ := by rw [← Finset.mul_sum, P.sum_sub_eq]

private theorem band_card (n : ℕ) : (band n).card = 3 * n - 2 := by
  classical
  cases n with
  | zero => simp [band]
  | succ n =>
    let d := Finset.univ.image fun i : Fin (n + 1) => (i, i)
    let u := Finset.univ.image fun i : Fin n => (i.castSucc, i.succ)
    let l := Finset.univ.image fun i : Fin n => (i.succ, i.castSucc)
    have hd (p : Fin (n + 1) × Fin (n + 1)) : p ∈ d ↔ p.1.val = p.2.val := by
      rcases p with ⟨i, j⟩; change (i, j) ∈ d ↔ i.val = j.val
      constructor
      · intro hp; obtain ⟨k, _, he⟩ := Finset.mem_image.mp hp
        exact congrArg Fin.val ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))
      · intro he; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Prod.ext rfl (Fin.ext he)⟩
    have hu (p : Fin (n + 1) × Fin (n + 1)) : p ∈ u ↔ p.2.val = p.1.val + 1 := by
      rcases p with ⟨i, j⟩; constructor
      · rintro h; obtain ⟨k, _, he⟩ := Finset.mem_image.mp h
        have h1 := congrArg (fun p : Fin (n + 1) × Fin (n + 1) => p.1.val) he
        have h2 := congrArg (fun p : Fin (n + 1) × Fin (n + 1) => p.2.val) he
        change k.val = i.val at h1
        change k.val + 1 = j.val at h2
        change j.val = i.val + 1
        omega
      · intro h; let k : Fin n := ⟨i.val, by dsimp only at h; omega⟩
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Prod.ext (Fin.ext rfl) (Fin.ext h.symm)⟩
    have hl (p : Fin (n + 1) × Fin (n + 1)) : p ∈ l ↔ p.1.val = p.2.val + 1 := by
      have swap : p ∈ l ↔ p.swap ∈ u := by
        constructor <;> rintro hp <;> obtain ⟨k, _, he⟩ := Finset.mem_image.mp hp
        · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, congrArg Prod.swap he⟩
        · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, congrArg Prod.swap he⟩
      exact swap.trans (hu p.swap)
    have he : band (n + 1) = (d ∪ u) ∪ l := by
      ext p; rw [mem_band, Finset.mem_union, Finset.mem_union, hd, hu, hl]; omega
    have hdu : Disjoint d u := Finset.disjoint_left.mpr fun {p} hp hq => by
      have := (hd p).mp hp; have := (hu p).mp hq; omega
    have hdul : Disjoint (d ∪ u) l := Finset.disjoint_left.mpr fun {p} hp hq => by
      rw [Finset.mem_union, hd, hu] at hp; have := (hl p).mp hq; omega
    rw [he, Finset.card_union_of_disjoint hdul, Finset.card_union_of_disjoint hdu]
    have dc : d.card = n + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]; simp
    have uc : u.card = n := by
      rw [Finset.card_image_of_injective _ (fun _ _ h =>
        Fin.castSucc_injective n (congrArg Prod.fst h))]; simp
    have lc : l.card = n := by
      rw [Finset.card_image_of_injective _ (fun _ _ h =>
        Fin.castSucc_injective n (congrArg Prod.snd h))]; simp
    rw [dc, uc, lc]; omega

/-- **Exact spectrum of diagonal-indicator sums on a uniform square grid.**
Suppose the same partition on each axis has $N$ intervals of equal length $w$.
For $N\ge1$ the attainable tagged sums for the diagonal indicator are precisely $kw^2$ for
integers $0\le k\le 3N-2$. The empty grid has only the zero sum; subtraction in its cell count
is truncated at zero.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.1, Exercise
10.1.11(a), p. 102, asks for the integral on the unit square. The full set of finite sums,
including the effect of choosing tags at cell corners, is derived here. -/
theorem uniform_spectrum {w : ℝ} (hw : ∀ i : Fin P.n, width i = w) (v : ℝ) :
    v ∈ values P ↔ ∃ k : ℕ, k ≤ 3 * P.n - 2 ∧ v = k * w ^ 2 := by
  classical
  rw [mem_values_iff]; constructor
  · rintro ⟨A, ha, rfl⟩; refine ⟨A.card, ?_, ?_⟩
    · rw [← band_card]; exact Finset.card_le_card fun p hp => (mem_band p).mpr (ha p hp)
    · simp_rw [hw]; simp [sq, nsmul_eq_mul]
  · rintro ⟨k, hk, rfl⟩; rw [← band_card] at hk
    obtain ⟨A, hA, hc⟩ := Finset.exists_subset_card_eq hk
    refine ⟨A, fun p hp => (mem_band p).mp (hA hp), ?_⟩
    simp_rw [hw]; simp [sq, nsmul_eq_mul, hc]

end DiagonalTagSums
