/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedProjectiveSimplexReflexive
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.IntervalCases

/-!
# Hilbert basis elements of height greater than one

This module defines cone lattice points and Hilbert basis elements, and studies the two
height-two exceptions for the weights `(1^{2n-1}, 3n, 10n, 15n)` when `n ≥ 2`.

## References

* Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
  Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
  A60, Theorem 13.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Lattice points of the cone over a polytope.** For a set $P \subseteq \mathbb{R}^n$, a pair
$(t, w)$ with $t \in \mathbb{N}$ and $w \in \mathbb{Z}^n$ is a lattice point of the cone over $P$
when $w$ is a lattice point of the dilate $tP = \{t y : y \in P\}$.

For a convex polytope $P$ the slice of the cone over $P$ at height $t$ is $tP$, so this describes
the lattice points of the cone height by height, as in the definition of the integer
decomposition property.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 13. -/
public def IsConeLatticePoint {n : ℕ} (P : Set (Fin n → ℝ))
    (a : ℕ × (Fin n → ℤ)) : Prop := IsLatticePoint (polytopeDilate a.1 P) a.2

/-- **Hilbert basis elements of the cone over a polytope.** Let $P \subseteq \mathbb{R}^n$. A pair
$a = (t, w)$ with $t \in \mathbb{N}$ and $w \in \mathbb{Z}^n$ is a Hilbert basis element of the
cone over $P$ when $a$ is a lattice point of that cone (that is, $w$ is a lattice point of
$tP = \{t y : y \in P\}$), $a \ne 0$, and $a$ is irreducible: whenever $a = b + c$ with $b$ and
$c$ lattice points of the cone over $P$, we have $b = 0$ or $c = 0$.

For a lattice polytope the cone is pointed, and its irreducible lattice points are exactly the
minimal generating set, the Hilbert basis, of the monoid of lattice points of the cone.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 13. -/
public def IsHilbertBasisElement {n : ℕ} (P : Set (Fin n → ℝ))
    (a : ℕ × (Fin n → ℤ)) : Prop :=
  IsConeLatticePoint P a ∧ a ≠ 0 ∧
    ∀ b c : ℕ × (Fin n → ℤ), IsConeLatticePoint P b → IsConeLatticePoint P c →
      a = b + c → b = 0 ∨ c = 0

/-- **Hilbert basis of the cone over a polytope.** For $P \subseteq \mathbb{R}^n$, call a pair
$(t, w) \in \mathbb{N} \times \mathbb{Z}^n$ a cone lattice point of $P$ when $w$ is a lattice point
of the dilate $tP = \{t y : y \in P\}$. The Hilbert basis of $P$ is the set of nonzero cone
lattice points $a$ of $P$ that are irreducible: whenever $a = b + c$ with $b$ and $c$ cone
lattice points of $P$, one of $b$ and $c$ is zero.

For a nonempty lattice polytope $P$ the cone lattice points form a positive monoid, whose
irreducible nonzero elements are exactly its minimal generating set, so this is then an equivalent
formulation of the usual Hilbert basis.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 13. -/
public def hilbertBasis {n : ℕ} (P : Set (Fin n → ℝ)) : Set (ℕ × (Fin n → ℤ)) :=
  {a | IsHilbertBasisElement P a}

private def tailVector (n : ℕ) (u v w : ℤ) : Fin (2 * n + 2) → ℤ := fun i =>
  if i.val = 2 * n - 1 then u else if i.val = 2 * n then v
  else if i.val = 2 * n + 1 then w else 0

private theorem sum_tailVector (n : ℕ) (hn : 2 ≤ n) (u v w : ℤ) :
    ∑ i, tailVector n u v w i = u + v + w := by
  have h : tailVector n u v w =
      Pi.single (⟨2 * n - 1, by omega⟩ : Fin (2 * n + 2)) u +
      Pi.single (⟨2 * n, by omega⟩ : Fin (2 * n + 2)) v +
      Pi.single (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2)) w := by
    funext i
    simp only [tailVector, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  rw [h]
  simp [Finset.sum_add_distrib]

private theorem sum_weights (n : ℕ) (hn : 2 ≤ n) :
    1 + ∑ i, (almostIDPWeights n i : ℤ) = 30 * n := by
  have h : (fun i => (almostIDPWeights n i : ℤ)) =
      fun i => 1 + tailVector n (3 * n - 1) (10 * n - 1) (15 * n - 1) i := by
    funext i
    simp only [almostIDPWeights, tailVector]
    split_ifs <;> simp_all <;> omega
  rw [h, Finset.sum_add_distrib, sum_tailVector n hn]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private def denominator (n : ℕ) (i : Fin (2 * n + 2)) : ℤ :=
  if i.val < 2 * n - 1 then 30 * n else if i.val = 2 * n - 1 then 10
  else if i.val = 2 * n then 3 else 2

private theorem denominator_pos (n : ℕ) (hn : 2 ≤ n) (i : Fin (2 * n + 2)) :
    0 < denominator n i := by
  simp only [denominator]
  split_ifs <;> omega

private theorem weight_mul_denominator (n : ℕ) (_hn : 2 ≤ n)
    (i : Fin (2 * n + 2)) :
    (almostIDPWeights n i : ℤ) * denominator n i = 30 * n := by
  simp only [almostIDPWeights, denominator]
  split_ifs <;> push_cast <;> ring

private def residue (n : ℕ) (a : ℕ × (Fin (2 * n + 2) → ℤ)) : ℤ :=
  a.1 - ∑ i, a.2 i

private theorem cone_iff (n : ℕ) (hn : 2 ≤ n)
    (a : ℕ × (Fin (2 * n + 2) → ℤ)) :
    IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) a ↔
      0 ≤ residue n a ∧ ∀ i, -(residue n a / denominator n i) ≤ a.2 i := by
  classical
  let N : ℝ := 30 * n
  have hN : 0 < N := by dsimp [N]; positivity
  have hqsum : 1 + ∑ i, (almostIDPWeights n i : ℝ) = N := by
    dsimp [N]
    exact_mod_cast sum_weights n hn
  have hqd (i : Fin (2 * n + 2)) :
      (almostIDPWeights n i : ℝ) * denominator n i = N := by
    dsimp [N]
    exact_mod_cast weight_mul_denominator n hn i
  have hsum : (residue n a : ℝ) = a.1 - ∑ i, (a.2 i : ℝ) := by
    simp [residue]
  constructor
  · rintro ⟨y, hy, hxy⟩
    obtain ⟨ι, _, w, z, hw, hw1, hz, hyz⟩ :=
      mem_convexHull_iff_exists_fintype.mp hy
    have hz0 (j : ι) : 0 ≤ 1 - ∑ i, z j i := by
      rcases hz j with ⟨i, hi⟩ | hi
      · rw [← hi]
        simp
      · rw [Set.mem_singleton_iff] at hi
        rw [hi]
        simp only [Finset.sum_neg_distrib, sub_neg_eq_add]
        rw [hqsum]
        exact hN.le
    have hzi (j : ι) (i : Fin (2 * n + 2)) :
        0 ≤ (denominator n i : ℝ) * z j i + (1 - ∑ l, z j l) := by
      rcases hz j with ⟨l, hl⟩ | hl
      · rw [← hl]
        simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true, sub_self, add_zero]
        exact mul_nonneg (by exact_mod_cast (denominator_pos n hn i).le)
          (by simp only [Pi.single_apply]; split_ifs <;> positivity)
      · rw [Set.mem_singleton_iff] at hl
        rw [hl]
        simp only [Finset.sum_neg_distrib]
        nlinarith [hqd i]
    have hyi (i : Fin (2 * n + 2)) : y i = ∑ j, w j * z j i := by
      rw [← hyz]
      simp
    have hys : ∑ i, y i = ∑ j, w j * ∑ i, z j i := by
      simp_rw [hyi, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hy0 : 0 ≤ 1 - ∑ i, y i := by
      have h := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        mul_nonneg (hw j) (hz0 j)
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at h
      rwa [hw1, ← hys] at h
    have hypos (i : Fin (2 * n + 2)) :
        0 ≤ (denominator n i : ℝ) * y i + (1 - ∑ l, y l) := by
      have h := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        mul_nonneg (hw j) (hzi j i)
      simp only [mul_add, mul_sub, mul_one, Finset.sum_add_distrib,
        Finset.sum_sub_distrib] at h
      have he : ∑ j, w j * ((denominator n i : ℝ) * z j i) =
          (denominator n i : ℝ) * y i := by
        rw [hyi, Finset.mul_sum]
        congr 1
        ext j
        ring
      rwa [he, hw1, ← hys] at h
    have hai (i : Fin (2 * n + 2)) : (a.2 i : ℝ) = a.1 * y i := congrFun hxy i
    have hr : (residue n a : ℝ) = a.1 * (1 - ∑ i, y i) := by
      rw [hsum]
      simp_rw [hai]
      rw [← Finset.mul_sum]
      ring
    refine ⟨?_, fun i => ?_⟩
    · have h : (0 : ℝ) ≤ residue n a := by
        rw [hr]
        exact mul_nonneg (Nat.cast_nonneg _) hy0
      exact_mod_cast h
    · have h : (0 : ℝ) ≤ (denominator n i : ℝ) * a.2 i + residue n a := by
        rw [hai, hr]
        nlinarith [mul_nonneg (Nat.cast_nonneg a.1) (hypos i)]
      have hz : denominator n i * a.2 i + residue n a ≥ 0 := by exact_mod_cast h
      have hdiv := (Int.le_ediv_iff_mul_le (denominator_pos n hn i)).2
        (show -(a.2 i) * denominator n i ≤ residue n a by nlinarith)
      omega
  · rintro ⟨hr, hi⟩
    have hlin (i : Fin (2 * n + 2)) :
        0 ≤ N * (a.2 i : ℝ) + (almostIDPWeights n i : ℝ) * residue n a := by
      have hd := denominator_pos n hn i
      have h := (Int.le_ediv_iff_mul_le hd).1 (show -(a.2 i) ≤
        residue n a / denominator n i by have := hi i; omega)
      have h' : -(a.2 i : ℝ) * denominator n i ≤ residue n a := by exact_mod_cast h
      have hq : (0 : ℝ) ≤ almostIDPWeights n i := Nat.cast_nonneg _
      have he : N * (a.2 i : ℝ) + (almostIDPWeights n i : ℝ) * residue n a =
          (almostIDPWeights n i : ℝ) * ((a.2 i : ℝ) * denominator n i + residue n a) := by
        rw [mul_add, ← mul_left_comm, hqd i]
        ring
      rw [he]
      exact mul_nonneg hq (by linarith)
    rcases Nat.eq_zero_or_pos a.1 with ht | ht
    · have h := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hlin i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
      have hr' : (0 : ℝ) ≤ residue n a := by exact_mod_cast hr
      have hr0 : (residue n a : ℝ) = 0 := by
        rw [ht, Nat.cast_zero] at hsum
        nlinarith [hqsum]
      have hxnonneg (i : Fin (2 * n + 2)) : (0 : ℝ) ≤ a.2 i := by
        have h := hlin i
        rw [hr0, mul_zero, add_zero] at h
        exact nonneg_of_mul_nonneg_right h hN
      have hxs : ∑ i, (a.2 i : ℝ) = 0 := by
        rw [ht, Nat.cast_zero, hr0] at hsum
        linarith
      have hx0 (i : Fin (2 * n + 2)) : (a.2 i : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hxnonneg j).mp hxs i (Finset.mem_univ i)
      refine ⟨fun i => -(almostIDPWeights n i : ℝ),
        subset_convexHull ℝ _ (Or.inr rfl), ?_⟩
      funext i
      simp [ht, hx0 i]
    · have ht' : (0 : ℝ) < a.1 := by exact_mod_cast ht
      let w : Option (Fin (2 * n + 2)) → ℝ := fun o =>
        Option.elim o ((residue n a : ℝ) / (N * a.1))
          (fun i => (N * a.2 i + (almostIDPWeights n i : ℝ) * residue n a) / (N * a.1))
      let z : Option (Fin (2 * n + 2)) → (Fin (2 * n + 2) → ℝ) := fun o =>
        Option.elim o (fun i => -(almostIDPWeights n i : ℝ)) (fun i => Pi.single i 1)
      refine ⟨∑ o, w o • z o, ?_, ?_⟩
      · apply mem_convexHull_of_exists_fintype w z
        · intro o
          cases o with
          | none => exact div_nonneg (by exact_mod_cast hr) (mul_pos hN ht').le
          | some i => exact div_nonneg (hlin i) (mul_pos hN ht').le
        · simp only [Fintype.sum_option, w, Option.elim]
          rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [← add_div]
          apply (div_eq_one_iff_eq (ne_of_gt (mul_pos hN ht'))).mpr
          linear_combination (residue n a : ℝ) * hqsum + N * hsum
        · intro o
          cases o with
          | none => exact Or.inr rfl
          | some i => exact Or.inl ⟨i, rfl⟩
        · rfl
      · funext i
        simp only [w, z, Fintype.sum_option, Finset.sum_apply, Pi.smul_apply,
          Option.elim, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        field_simp
        ring

private theorem residue_add (n : ℕ) (a b : ℕ × (Fin (2 * n + 2) → ℤ)) :
    residue n (a + b) = residue n a + residue n b := by
  simp [residue, Finset.sum_add_distrib]
  ring

private def column (n b : ℕ) : ℕ × (Fin (2 * n + 2) → ℤ) :=
  (b - b / 10 - b / 3 - b / 2,
    tailVector n (-(b / 10 : ℕ)) (-(b / 3 : ℕ)) (-(b / 2 : ℕ)))

private theorem column_residue (n : ℕ) (hn : 2 ≤ n) (b : ℕ) :
    residue n (column n b) = b := by
  simp only [residue, column, sum_tailVector n hn]
  omega

private theorem column_mem (n : ℕ) (hn : 2 ≤ n) (b : ℕ) (hb : b < 30 * n) :
    IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) (column n b) := by
  rw [cone_iff n hn, column_residue n hn]
  refine ⟨by omega, fun i => ?_⟩
  simp only [column, tailVector, denominator]
  have hz : (b : ℤ) / (30 * n) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  split_ifs <;> omega

private theorem cone_height_zero (n : ℕ) (q : Fin n → ℕ) (a : ℕ × (Fin n → ℤ))
    (ha : IsConeLatticePoint (weightedSimplex q) a) (h : a.1 = 0) :
    a = 0 := by
  obtain ⟨y, _, hy⟩ := ha
  apply Prod.ext h
  funext i
  have := congrFun hy i
  simpa [h] using this

private theorem hilbert_coordinates (n : ℕ) (hn : 2 ≤ n)
    (a : ℕ × (Fin (2 * n + 2) → ℤ))
    (ha : a ∈ hilbertBasis (weightedSimplex (almostIDPWeights n))) (hk : 1 < a.1) :
    ∀ i, a.2 i = -(residue n a / denominator n i) := by
  obtain ⟨h0, hi⟩ := (cone_iff n hn a).1 ha.1
  intro i
  by_contra hne
  have hlt : -(residue n a / denominator n i) < a.2 i := lt_of_le_of_ne (hi i) (Ne.symm hne)
  let v : ℕ × (Fin (2 * n + 2) → ℤ) := (1, Pi.single i 1)
  let c : ℕ × (Fin (2 * n + 2) → ℤ) := (a.1 - 1, a.2 - Pi.single i 1)
  have hv : IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) v := by
    have hvres : residue n v = 0 := by simp [residue, v]
    rw [cone_iff n hn, hvres]
    refine ⟨le_rfl, fun j => ?_⟩
    simp only [v, Int.zero_ediv, neg_zero, Pi.single_apply]
    split_ifs <;> omega
  have hcres : residue n c = residue n a := by
    simp only [residue, c, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single',
      Finset.mem_univ, ite_true]
    omega
  have hc : IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) c := by
    rw [cone_iff n hn, hcres]
    refine ⟨h0, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp only [c, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simpa [c, Pi.single_apply, hj] using hi j
  have hac : a = v + c := by
    apply Prod.ext
    · simp only [v, c, Prod.fst_add]
      omega
    · funext j
      simp [v, c]
  rcases ha.2.2 v c hv hc hac with h | h
  · have := congrArg Prod.fst h
    simp [v] at this
  · have := congrArg Prod.fst h
    simp only [c, Prod.fst_zero] at this
    omega

private theorem hilbert_residue_lt (n : ℕ) (hn : 2 ≤ n)
    (a : ℕ × (Fin (2 * n + 2) → ℤ))
    (ha : a ∈ hilbertBasis (weightedSimplex (almostIDPWeights n))) (hk : 1 < a.1) :
    residue n a < 30 * n := by
  obtain ⟨h0, hi⟩ := (cone_iff n hn a).1 ha.1
  by_contra hge
  have hge : 30 * (n : ℤ) ≤ residue n a := by omega
  let v : ℕ × (Fin (2 * n + 2) → ℤ) := (1, fun i => -(almostIDPWeights n i : ℤ))
  let c : ℕ × (Fin (2 * n + 2) → ℤ) :=
    (a.1 - 1, fun i => a.2 i + (almostIDPWeights n i : ℤ))
  have hv : IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) v := by
    rw [IsConeLatticePoint, polytopeDilate_one]
    have hmem : (fun i => -(almostIDPWeights n i : ℝ)) ∈
        weightedSimplex (almostIDPWeights n) := subset_convexHull ℝ _ (Or.inr rfl)
    simpa [v, IsLatticePoint] using hmem
  have hcres : residue n c = residue n a - 30 * n := by
    have hs := sum_weights n hn
    simp only [residue, c, Finset.sum_add_distrib]
    omega
  have hc : IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) c := by
    rw [cone_iff n hn, hcres]
    refine ⟨by omega, fun i => ?_⟩
    have hd := denominator_pos n hn i
    have he := weight_mul_denominator n hn i
    have hdiv : denominator n i ∣ 30 * (n : ℤ) := ⟨almostIDPWeights n i, by nlinarith⟩
    have hqdiv : 30 * (n : ℤ) / denominator n i = almostIDPWeights n i := by
      rw [← he, Int.mul_ediv_cancel _ (ne_of_gt hd)]
    rw [Int.sub_ediv_of_dvd _ hdiv, hqdiv]
    have := hi i
    change -(residue n a / denominator n i - almostIDPWeights n i) ≤
      a.2 i + (almostIDPWeights n i : ℤ)
    omega
  have hac : a = v + c := by
    apply Prod.ext
    · simp only [v, c, Prod.fst_add]
      omega
    · funext i
      simp [v, c]
  rcases ha.2.2 v c hv hc hac with h | h
  · have := congrArg Prod.fst h
    simp [v] at this
  · have := congrArg Prod.fst h
    simp only [c, Prod.fst_zero] at this
    omega

private theorem hilbert_eq_column (n : ℕ) (hn : 2 ≤ n)
    (a : ℕ × (Fin (2 * n + 2) → ℤ))
    (ha : a ∈ hilbertBasis (weightedSimplex (almostIDPWeights n))) (hk : 1 < a.1) :
    ∃ b : ℕ, b < 30 * n ∧ a = column n b := by
  obtain ⟨h0, _⟩ := (cone_iff n hn a).1 ha.1
  have hlt := hilbert_residue_lt n hn a ha hk
  have hcoords := hilbert_coordinates n hn a ha hk
  let b := (residue n a).toNat
  have hb : (b : ℤ) = residue n a := Int.toNat_of_nonneg h0
  have hbsmall : b < 30 * n := by omega
  have hz : (b : ℤ) / (30 * n) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hx : a.2 = (column n b).2 := by
    funext i
    rw [hcoords i, ← hb]
    simp only [denominator, column, tailVector]
    split_ifs <;> omega
  refine ⟨b, hbsmall, Prod.ext ?_ hx⟩
  have hs := sum_tailVector n hn (-(b / 10 : ℕ)) (-(b / 3 : ℕ)) (-(b / 2 : ℕ))
  have hr : (a.1 : ℤ) - ∑ i, a.2 i = b := hb.symm
  rw [hx] at hr
  simp only [column] at hr
  rw [hs] at hr
  simp only [column]
  omega

private theorem column_add (n b c : ℕ)
    (h10 : (b + c) / 10 = b / 10 + c / 10)
    (h3 : (b + c) / 3 = b / 3 + c / 3)
    (h2 : (b + c) / 2 = b / 2 + c / 2) :
    column n (b + c) = column n b + column n c := by
  apply Prod.ext
  · simp only [column, Prod.fst_add]
    omega
  · funext i
    simp only [column, Prod.snd_add, Pi.add_apply, tailVector]
    split_ifs <;> omega

private theorem column_ne_zero (n : ℕ) (hn : 2 ≤ n) (b : ℕ) (hb : 0 < b) :
    column n b ≠ 0 := by
  intro h
  have hres := column_residue n hn b
  rw [h] at hres
  simp only [residue, Prod.fst_zero, Nat.cast_zero, Prod.snd_zero,
    Pi.zero_apply, Finset.sum_const_zero, sub_zero] at hres
  omega

private theorem column_irreducible_residue (n : ℕ) (hn : 2 ≤ n) (b : ℕ)
    (hb : b < 30 * n)
    (ha : column n b ∈ hilbertBasis (weightedSimplex (almostIDPWeights n))) :
    ∀ d e : ℕ, d + e = b → (d + e) / 10 = d / 10 + e / 10 →
      (d + e) / 3 = d / 3 + e / 3 → (d + e) / 2 = d / 2 + e / 2 →
      d = 0 ∨ e = 0 := by
  intro d e hsum h10 h3 h2
  have hd : d < 30 * n := by omega
  have he : e < 30 * n := by omega
  have heq : column n b = column n d + column n e := by
    rw [← hsum]
    exact column_add n d e h10 h3 h2
  rcases ha.2.2 (column n d) (column n e) (column_mem n hn d hd)
    (column_mem n hn e he) heq with h | h
  · left
    by_contra hne
    exact column_ne_zero n hn d (by omega) h
  · right
    by_contra hne
    exact column_ne_zero n hn e (by omega) h

private theorem high_column_residue (n : ℕ) (hn : 2 ≤ n) (b : ℕ)
    (hb : b < 30 * n)
    (ha : column n b ∈ hilbertBasis (weightedSimplex (almostIDPWeights n)))
    (hk : 1 < (column n b).1) : b = 21 ∨ b = 30 := by
  have hind := column_irreducible_residue n hn b hb ha
  have hsmall : b ≤ 30 := by
    by_contra h
    have hpos : 0 < b - 30 := by omega
    have hsum : 30 + (b - 30) = b := by omega
    have h10 : (30 + (b - 30)) / 10 = 30 / 10 + (b - 30) / 10 := by omega
    have h3 : (30 + (b - 30)) / 3 = 30 / 3 + (b - 30) / 3 := by omega
    have h2 : (30 + (b - 30)) / 2 = 30 / 2 + (b - 30) / 2 := by omega
    rcases hind 30 (b - 30) hsum h10 h3 h2 with h0 | h0 <;> omega
  have hk' : 1 < b - b / 10 - b / 3 - b / 2 := hk
  interval_cases b
  · norm_num at hk'
  · norm_num at hk'
  · norm_num at hk'
  · norm_num at hk'
  · norm_num at hk'
  · have h := hind 1 4 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · norm_num at hk'
  · have h := hind 1 6 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 2 6 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 3 6 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · norm_num at hk'
  · have h := hind 1 10 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · norm_num at hk'
  · have h := hind 1 12 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 2 12 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 3 12 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 4 12 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 1 16 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 6 12 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 1 18 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 10 10 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · left
    rfl
  · have h := hind 10 12 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 1 22 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 12 12 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 1 24 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 2 24 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 3 24 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 4 24 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · have h := hind 1 28 (by decide) (by decide) (by decide) (by decide)
    norm_num at h
  · right
    rfl

private theorem column_split (n : ℕ) (hn : 2 ≤ n) (A : ℕ) (hA : A ≤ 30)
    (b c : ℕ × (Fin (2 * n + 2) → ℤ))
    (hb : IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) b)
    (hc : IsConeLatticePoint (weightedSimplex (almostIDPWeights n)) c)
    (heq : column n A = b + c) :
    b = column n (residue n b).toNat ∧ c = column n (residue n c).toNat := by
  obtain ⟨hb0, hbi⟩ := (cone_iff n hn b).1 hb
  obtain ⟨hc0, hci⟩ := (cone_iff n hn c).1 hc
  have hres := congrArg (residue n) heq
  rw [column_residue n hn, residue_add] at hres
  let r := (residue n b).toNat
  let s := (residue n c).toNat
  have hr : (r : ℤ) = residue n b := Int.toNat_of_nonneg hb0
  have hs : (s : ℤ) = residue n c := Int.toNat_of_nonneg hc0
  have hrs : r + s = A := by omega
  have hbr0 : residue n b / (30 * n) = 0 :=
    Int.ediv_eq_zero_of_lt hb0 (by omega)
  have hcr0 : residue n c / (30 * n) = 0 :=
    Int.ediv_eq_zero_of_lt hc0 (by omega)
  have hbc : b.2 = (column n r).2 ∧ c.2 = (column n s).2 := by
    have hpoint : ∀ i, b.2 i = (column n r).2 i ∧ c.2 i = (column n s).2 i := by
      intro i
      have hxi := congrFun (congrArg Prod.snd heq) i
      change (column n A).2 i = b.2 i + c.2 i at hxi
      have hbi := hbi i
      have hci := hci i
      simp only [column, tailVector] at hxi ⊢
      simp only [denominator] at hbi hci
      split_ifs at hxi hbi hci ⊢ <;> omega
    exact ⟨funext fun i => (hpoint i).1, funext fun i => (hpoint i).2⟩
  constructor
  · apply Prod.ext ?_ hbc.1
    have h := column_residue n hn r
    simp only [residue] at h
    rw [← hbc.1] at h
    change b.1 = (column n r).1
    dsimp [residue] at hr
    omega
  · apply Prod.ext ?_ hbc.2
    have h := column_residue n hn s
    simp only [residue] at h
    rw [← hbc.2] at h
    change c.1 = (column n s).1
    dsimp [residue] at hs
    omega

private theorem column_add_floors (n : ℕ) (hn : 2 ≤ n) (A r s : ℕ)
    (heq : column n A = column n r + column n s) :
    A / 10 = r / 10 + s / 10 ∧ A / 3 = r / 3 + s / 3 ∧ A / 2 = r / 2 + s / 2 := by
  have h10 := congrFun (congrArg Prod.snd heq)
    (⟨2 * n - 1, by omega⟩ : Fin (2 * n + 2))
  have h3 := congrFun (congrArg Prod.snd heq)
    (⟨2 * n, by omega⟩ : Fin (2 * n + 2))
  have h2 := congrFun (congrArg Prod.snd heq)
    (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2))
  simp [column, tailVector] at h10
  simp [column, tailVector, show 2 * n ≠ 2 * n - 1 by omega] at h3
  simp [column, tailVector, show 2 * n + 1 ≠ 2 * n - 1 by omega] at h2
  omega

private theorem no_split_21 (r s : ℕ) (hrs : r + s = 21)
    (hr : r - r / 10 - r / 3 - r / 2 = 1)
    (_hs : s - s / 10 - s / 3 - s / 2 = 1)
    (h10 : 21 / 10 = r / 10 + s / 10)
    (h3 : 21 / 3 = r / 3 + s / 3)
    (h2 : 21 / 2 = r / 2 + s / 2) : False := by
  have hbound : r ≤ 21 := by omega
  interval_cases r <;> omega
private theorem no_split_30 (r s : ℕ) (hrs : r + s = 30)
    (_hr : r - r / 10 - r / 3 - r / 2 = 1)
    (hs : s - s / 10 - s / 3 - s / 2 = 1)
    (h10 : 30 / 10 = r / 10 + s / 10)
    (h3 : 30 / 3 = r / 3 + s / 3)
    (h2 : 30 / 2 = r / 2 + s / 2) : False := by
  omega

private theorem exceptional_irreducible (n : ℕ) (hn : 2 ≤ n) (A : ℕ)
    (hA : A = 21 ∨ A = 30) :
    column n A ∈ hilbertBasis (weightedSimplex (almostIDPWeights n)) := by
  have hsmall : A ≤ 30 := by omega
  have hpos : 0 < A := by omega
  refine ⟨column_mem n hn A (by omega), column_ne_zero n hn A hpos, ?_⟩
  intro b c hb hc heq
  have hsplit := column_split n hn A hsmall b c hb hc heq
  obtain ⟨hb0, _⟩ := (cone_iff n hn b).1 hb
  obtain ⟨hc0, _⟩ := (cone_iff n hn c).1 hc
  have hres := congrArg (residue n) heq
  rw [column_residue n hn, residue_add] at hres
  let r := (residue n b).toNat
  let s := (residue n c).toNat
  have hr : (r : ℤ) = residue n b := Int.toNat_of_nonneg hb0
  have hs : (s : ℤ) = residue n c := Int.toNat_of_nonneg hc0
  have hrs : r + s = A := by omega
  by_cases hbr : b.1 = 0
  · exact Or.inl (cone_height_zero _ (almostIDPWeights n) b hb hbr)
  by_cases hcs : c.1 = 0
  · exact Or.inr (cone_height_zero _ (almostIDPWeights n) c hc hcs)
  have hheight := congrArg Prod.fst heq
  have hAheight : (column n A).1 = 2 := by rcases hA with rfl | rfl <;> rfl
  simp only [Prod.fst_add, hAheight] at hheight
  have hb1 : b.1 = 1 := by omega
  have hc1 : c.1 = 1 := by omega
  have hrheight : r - r / 10 - r / 3 - r / 2 = 1 := by
    rw [hsplit.1] at hb1
    exact hb1
  have hsheight : s - s / 10 - s / 3 - s / 2 = 1 := by
    rw [hsplit.2] at hc1
    exact hc1
  have hcols : column n A = column n r + column n s :=
    heq.trans (congrArg₂ (· + ·) hsplit.1 hsplit.2)
  obtain ⟨h10, h3, h2⟩ := column_add_floors n hn A r s hcols
  rcases hA with rfl | rfl
  · exact False.elim (no_split_21 r s hrs hrheight hsheight h10 h3 h2)
  · exact False.elim (no_split_30 r s hrs hrheight hsheight h10 h3 h2)

/-- **Exactly two Hilbert basis elements of height two.** Let $n \ge 2$ and let
$q(n) = (1^{2n-1}, 3n, 10n, 15n)$, that is, $2n - 1$ ones followed by $3n$, $10n$, $15n$. Write the
elements of the Hilbert basis of the cone over the weighted projective simplex $\Delta_{(1,q(n))}$
as pairs $(k, w)$ with height $k \in \mathbb{N}$ and $w \in \mathbb{Z}^{2n+2}$. Exactly two elements
of this Hilbert basis have height $k > 1$, and every element of height $k > 1$ has height $k = 2$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 13. -/
public theorem almostIDP_exactly_two_height_two (n : ℕ) (hn : 2 ≤ n) :
    Set.ncard {a ∈ hilbertBasis (weightedSimplex (almostIDPWeights n)) | 1 < a.1} = 2 ∧
    ∀ a ∈ hilbertBasis (weightedSimplex (almostIDPWeights n)), 1 < a.1 → a.1 = 2 := by
  have hset : {a ∈ hilbertBasis (weightedSimplex (almostIDPWeights n)) | 1 < a.1} =
      {column n 21, column n 30} := by
    ext a
    constructor
    · rintro ⟨ha, hk⟩
      obtain ⟨b, hb, rfl⟩ := hilbert_eq_column n hn a ha hk
      rcases high_column_residue n hn b hb ha hk with rfl | rfl <;> simp
    · intro h
      rcases Set.mem_insert_iff.1 h with rfl | h
      · exact ⟨exceptional_irreducible n hn 21 (Or.inl rfl), by norm_num [column]⟩
      · rw [Set.mem_singleton_iff] at h
        subst a
        exact ⟨exceptional_irreducible n hn 30 (Or.inr rfl), by norm_num [column]⟩
  have hne : column n 21 ≠ column n 30 := by
    intro h
    have hres := congrArg (residue n) h
    rw [column_residue n hn, column_residue n hn] at hres
    norm_num at hres
  refine ⟨by rw [hset]; exact Set.ncard_pair hne, ?_⟩
  intro a ha hk
  have hmem : a ∈ ({column n 21, column n 30} : Set _) := hset ▸ ⟨ha, hk⟩
  rcases Set.mem_insert_iff.1 hmem with rfl | h
  · rfl
  · rw [Set.mem_singleton_iff] at h
    subst a
    rfl

end

end MetaMathlibExt
