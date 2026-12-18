/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Geometry.SzemerediTrotter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounding `k`-rich lines (Erdős Problem 1069)

Erdős Problem 1069 (Erdős, Croft and Purdy): given any `n` points in `ℝ²`, the number of lines
containing at least `k` of the points is, provided `k ≤ n^{1/2}`, `≪ n² / k³`.

Source: T. F. Bloom, Erdős Problems, Problem #1069, https://www.erdosproblems.com/1069 (status
SOLVED). UnsolvedMath record UM-30007152 (`EP-1069`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`k ≥ 2`: for `k ≤ 1` there are infinitely many `k`-rich lines. A line with at least two of the
points is `line[ℝ, p, q]` for two of them, so `k`-rich lines are counted among those; the constant
is absolute.
-/

@[expose] public section

namespace MathlibExt.Geometry.RichLinesSzemerediTrotterErdosProblem1069Wanted

/-- The lines through two distinct points of `P ⊆ ℝ²` that contain at least `k` points of `P`. -/
def richLines (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  {L | (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ L = line[ℝ, p, q]) ∧
    k ≤ ((P : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard}

/-- Erdős Problem 1069 (Erdős, Croft and Purdy): for `n` points in the plane and `2 ≤ k ≤ n^{1/2}`,
the number of lines containing at least `k` of the points is `O(n² / k³)`. -/
def richLinesBound : Prop :=
  ∃ C : ℝ, ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ), 2 ≤ k →
    (k : ℝ) ≤ Real.sqrt P.card → ((richLines P k).ncard : ℝ) ≤ C * (P.card : ℝ) ^ 2 / (k : ℝ) ^ 3

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- Each rich line is determined by an ordered pair of points of P.
private lemma exists_finset_richLines (P : Finset Plane) (k : ℕ) :
    ∃ L : Finset (AffineSubspace ℝ Plane), (L : Set _) = richLines P k ∧ L.card ≤ P.card ^ 2 := by
  classical
  let candidates := (P ×ˢ P).image (fun x => line[ℝ, x.1, x.2])
  refine ⟨candidates.filter (· ∈ richLines P k), ?_, ?_⟩
  · ext ℓ
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2
    · intro h
      obtain ⟨a, ha, b, hb, _, he⟩ := h.1
      apply Finset.mem_filter.mpr ⟨?_, h⟩
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, he.symm⟩
  · calc
      _ ≤ candidates.card := Finset.card_filter_le _ _
      _ ≤ (P ×ˢ P).card := Finset.card_image_le
      _ = _ := by rw [Finset.card_product, sq]

open Classical in
private lemma card_mul_le_incidences (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
    (k : ℕ) (h : ∀ ℓ ∈ L, ℓ ∈ richLines P k) :
    k * L.card ≤ ((P ×ˢ L).filter fun x => x.1 ∈ x.2).card := by
  classical
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  calc
    k * L.card = ∑ _ℓ ∈ L, k := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro ℓ hℓ
      have hpts : (↑(P.filter (· ∈ ℓ)) : Set Plane) = (P : Set Plane) ∩ (ℓ : Set Plane) := by
        ext p
        simp
      have hr := (h ℓ hℓ).2
      rw [← hpts, Set.ncard_coe_finset] at hr
      simpa only [Finset.card_filter] using hr

-- One of the three terms in the incidence bound accounts for at least a third of k * m.
-- The mixed term is cubed, the point term uses k² ≤ n, and the line term forces k ≤ 3A.
private lemma rich_count_of_incidence_bound {A n m k : ℝ} (hA : 0 < A) (hn : 0 ≤ n)
    (hm : 0 ≤ m) (hk : 0 < k) (hkn : k ^ 2 ≤ n) (hpairs : m ≤ n ^ 2)
    (hinc : k * m ≤ A * (n ^ (2 / 3 : ℝ) * m ^ (2 / 3 : ℝ) + n + m)) :
    m ≤ max (3 * A) ((3 * A) ^ 3) * n ^ 2 / k ^ 3 := by
  apply (le_div_iff₀ (pow_pos hk 3)).2
  rcases hm.eq_or_lt with rfl | hm
  · rw [zero_mul]
    positivity
  let D := 3 * A
  let x := n ^ (2 / 3 : ℝ) * m ^ (2 / 3 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have cases' : k * m ≤ D * x ∨ k * m ≤ D * n ∨ k * m ≤ D * m := by
    change k * m ≤ A * (x + n + m) at hinc
    dsimp only [D]
    by_contra! hh
    linarith only [hinc, hh.1, hh.2.1, hh.2.2]
  rcases cases' with h | h | h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right D (D ^ 3)) (sq_nonneg n))
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm)).mp
    have cube (u : ℝ) (hu : 0 ≤ u) : (u ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = u ^ (2 : ℕ) := by
      rw [← Real.rpow_mul_natCast hu]
      norm_num
    have hx : x ^ 3 = n ^ 2 * m ^ 2 := by
      dsimp only [x]
      rw [mul_pow, cube n hn, cube m hm.le]
    calc
      (m * k ^ 3) * m ^ 2 = (k * m) ^ 3 := by ring
      _ ≤ (D * x) ^ 3 := pow_le_pow_left₀ (mul_nonneg hk.le hm.le) h 3
      _ = _ := by rw [mul_pow, hx]; ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left D (D ^ 3)) (sq_nonneg n))
    calc
      m * k ^ 3 = (k * m) * k ^ 2 := by ring
      _ ≤ (D * n) * n := mul_le_mul h hkn (sq_nonneg k) (mul_nonneg hD hn)
      _ = _ := by ring
  · have hkd : k ≤ D := (mul_le_mul_iff_left₀ hm).mp h
    calc
      m * k ^ 3 ≤ n ^ 2 * D ^ 3 := mul_le_mul hpairs (pow_le_pow_left₀ hk.le hkd 3)
        (pow_nonneg hk.le _) (sq_nonneg n)
      _ = D ^ 3 * n ^ 2 := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right D (D ^ 3)) (sq_nonneg n)

/--
Resolved true: the Szemerédi-Trotter theorem bounds the number of `k`-rich lines by `O(n² / k³ + n /
k)`, which is `O(n² / k³)` for `k ≤ n^{1/2}`; erdosproblems.com/1069 lists the problem as solved by
Szemerédi and Trotter. Source: T. F. Bloom, Erdős Problems, Problem #1069,
https://www.erdosproblems.com/1069 (status SOLVED); resolution: E. Szemerédi and W. T. Trotter,
Extremal problems in discrete geometry, Combinatorica (1983), 381-392, the number of k-rich lines is
≪ n²/k³ + n/k (erdosproblems.com/1069: proved by Szemerédi and Trotter),
https://doi.org/10.1007/BF02579194.
-/
theorem richLinesBound_holds : richLinesBound := by
  classical
  obtain ⟨A, hA, hST⟩ := SzemerediTrotter.szemerediTrotter
  refine ⟨max (3 * A) ((3 * A) ^ 3), ?_⟩
  intro P k hk hkn
  obtain ⟨L, hL, hcard⟩ := exists_finset_richLines P k
  have hrich (ℓ) (hℓ : ℓ ∈ L) : ℓ ∈ richLines P k := by rw [← hL]; exact hℓ
  have hupper := hST P L (by
    intro ℓ hℓ
    obtain ⟨a, _, b, _, hab, he⟩ := (hrich ℓ hℓ).1
    exact ⟨a, b, hab, he⟩)
  rw [← hL, Set.ncard_coe_finset]
  apply rich_count_of_incidence_bound hA (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast (by omega : 0 < k))
    ((Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp hkn) (by exact_mod_cast hcard)
  exact le_trans (by exact_mod_cast card_mul_le_incidences P L k hrich) hupper

end MathlibExt.Geometry.RichLinesSzemerediTrotterErdosProblem1069Wanted
