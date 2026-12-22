/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Geometry.SzemerediTrotter

/-
# Bounding `k`-rich lines (Erdős Problem 1069)

Erdős Problem 1069 (Erdős, Croft and Purdy): given any `n` points in `ℝ²`, the number of lines
containing at least `k` of the points is, provided `k ≤ n^{1/2}`, `≪ n² / k³`.

The result follows from the Szemerédi–Trotter theorem `MathlibExt.Geometry.SzemerediTrotter.szemerediTrotter`.
-/

@[expose] public section

namespace MathlibExt.Geometry.RichLinesSzemerediTrotterErdosProblem1069Wanted

open MathlibExt.Geometry.SzemerediTrotter

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1069, https://www.erdosproblems.com/1069 (status
SOLVED). UnsolvedMath record UM-30007152 (`EP-1069`), dataset ulamai/UnsolvedMath v1.8.0.

`k ≥ 2`: for `k ≤ 1` there are infinitely many `k`-rich lines. A line with at least two of the
points is `line[ℝ, p, q]` for two of them, so `k`-rich lines are counted among those; the constant
is absolute.
-/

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

/-- Pure real-number step: from `k R ≤ C (n^{2/3} R^{2/3} + n + R)` to `R ≪ n² / k³`. -/
theorem rich_real (C : ℝ) (hC : 0 < C) (n R k : ℝ) (hn : 0 ≤ n) (hR : 0 ≤ R)
    (hk2 : 2 ≤ k) (hkn : k ^ 2 ≤ n) (hRn : R ≤ n ^ 2)
    (h : k * R ≤ C * (n ^ (2 / 3 : ℝ) * R ^ (2 / 3 : ℝ) + n + R)) :
    R ≤ ((6 * C) ^ 3 + 64 * C ^ 3 + 4 * C) * n ^ 2 / k ^ 3 := by
  have hk0 : 0 < k := by linarith
  have hk3 : 0 < k ^ 3 := pow_pos hk0 3
  set C' : ℝ := (6 * C) ^ 3 + 64 * C ^ 3 + 4 * C with hC'
  have hC6 : 0 ≤ (6 * C) ^ 3 := by positivity
  have hC64 : 0 ≤ 64 * C ^ 3 := by positivity
  rw [le_div_iff₀ hk3]
  by_cases hsmall : k ≤ 6 * C
  · have hk3' : k ^ 3 ≤ (6 * C) ^ 3 := pow_le_pow_left₀ hk0.le hsmall 3
    have hn2 : 0 ≤ n ^ 2 := by positivity
    calc R * k ^ 3 ≤ n ^ 2 * (6 * C) ^ 3 :=
          mul_le_mul hRn hk3' hk3.le hn2
      _ ≤ C' * n ^ 2 := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith) hn2
  · push_neg at hsmall
    set a : ℝ := R ^ (1 / 3 : ℝ) with ha
    set b : ℝ := n ^ (1 / 3 : ℝ) with hb
    have ha0 : 0 ≤ a := Real.rpow_nonneg hR _
    have hb0 : 0 ≤ b := Real.rpow_nonneg hn _
    have ha3 : a ^ 3 = R := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hR]; norm_num
    have hb3 : b ^ 3 = n := by
      rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hn]; norm_num
    have ha2 : R ^ (2 / 3 : ℝ) = a ^ 2 := by
      rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hR]; norm_num
    have hb2 : n ^ (2 / 3 : ℝ) = b ^ 2 := by
      rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hn]; norm_num
    rw [ha2, hb2, ← ha3, ← hb3] at h
    rw [← hb3] at hkn
    rw [← ha3, ← hb3]
    have hkC : k / 2 ≤ k - C := by linarith
    by_cases hba : b ≤ a ^ 2
    · -- the mixed term dominates
      have h1 : (k - C) * a ^ 3 ≤ 2 * C * (b ^ 2 * a ^ 2) := by
        have : C * b ^ 3 ≤ C * (b ^ 2 * a ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          calc b ^ 3 = b ^ 2 * b := by ring
            _ ≤ b ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left hba (by positivity)
        nlinarith
      rcases ha0.eq_or_lt with ha00 | hapos
      · rw [← ha00]
        have : 0 ≤ C' * (b ^ 3) ^ 2 := by positivity
        simpa using this
      · have h2 : (k - C) * a ≤ 2 * C * b ^ 2 := by
          have hapos2 : 0 < a ^ 2 := by positivity
          by_contra hcon
          push_neg at hcon
          have := mul_lt_mul_of_pos_left hcon hapos2
          nlinarith
        have h3 : k * a ≤ 4 * C * b ^ 2 := by nlinarith
        have h4 : (k * a) ^ 3 ≤ (4 * C * b ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h3 3
        have h5 : a ^ 3 * k ^ 3 ≤ 64 * C ^ 3 * (b ^ 3) ^ 2 := by
          calc a ^ 3 * k ^ 3 = (k * a) ^ 3 := by ring
            _ ≤ (4 * C * b ^ 2) ^ 3 := h4
            _ = 64 * C ^ 3 * (b ^ 3) ^ 2 := by ring
        have hb6 : 0 ≤ (b ^ 3) ^ 2 := by positivity
        calc a ^ 3 * k ^ 3 ≤ 64 * C ^ 3 * (b ^ 3) ^ 2 := h5
          _ ≤ C' * (b ^ 3) ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ hb6
              have : 0 ≤ 4 * C := by positivity
              linarith
    · -- the linear term dominates
      push_neg at hba
      have hb2a : b ^ 2 * a ^ 2 ≤ b ^ 3 := by
        calc b ^ 2 * a ^ 2 ≤ b ^ 2 * b := mul_le_mul_of_nonneg_left hba.le (by positivity)
          _ = b ^ 3 := by ring
      have h1 : (k - C) * a ^ 3 ≤ 2 * C * b ^ 3 := by nlinarith
      have h2 : k * a ^ 3 ≤ 4 * C * b ^ 3 := by
        have : (k / 2) * a ^ 3 ≤ (k - C) * a ^ 3 :=
          mul_le_mul_of_nonneg_right hkC (by positivity)
        nlinarith
      have hk2' : b ^ 3 * k ^ 2 ≤ b ^ 3 * b ^ 3 :=
        mul_le_mul_of_nonneg_left hkn (by positivity)
      have h3 : a ^ 3 * k ^ 3 ≤ 4 * C * (b ^ 3) ^ 2 := by
        have e : a ^ 3 * k ^ 3 = (k * a ^ 3) * k ^ 2 := by ring
        rw [e]
        calc (k * a ^ 3) * k ^ 2 ≤ (4 * C * b ^ 3) * k ^ 2 :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 4 * C * (b ^ 3 * k ^ 2) := by ring
          _ ≤ 4 * C * (b ^ 3 * b ^ 3) := mul_le_mul_of_nonneg_left hk2' (by positivity)
          _ = 4 * C * (b ^ 3) ^ 2 := by ring
      have hb6 : 0 ≤ (b ^ 3) ^ 2 := by positivity
      calc a ^ 3 * k ^ 3 ≤ 4 * C * (b ^ 3) ^ 2 := h3
        _ ≤ C' * (b ^ 3) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ hb6
            linarith

theorem ncard_inter_eq (P : Finset Plane) (ℓ : AffineSubspace ℝ Plane) [DecidablePred (· ∈ ℓ)] :
    ((P : Set Plane) ∩ (ℓ : Set Plane)).ncard = (P.filter (· ∈ ℓ)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [and_comm]

open Classical in
theorem incidence_ge (P : Finset Plane) (F : Finset (AffineSubspace ℝ Plane)) (k : ℕ)
    (hF : ∀ ℓ ∈ F, k ≤ (P.filter (· ∈ ℓ)).card) :
    k * F.card ≤ ((P.product F).filter fun x => x.1 ∈ x.2).card := by
  classical
  rw [Finset.card_filter, Finset.product_eq_sprod, Finset.sum_product_right]
  calc k * F.card = ∑ _ℓ ∈ F, k := by simp [mul_comm]
    _ ≤ ∑ ℓ ∈ F, ∑ p ∈ P, if p ∈ ℓ then 1 else 0 := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        rw [← Finset.card_filter]
        exact hF ℓ hℓ

/--
Resolved true: the Szemerédi-Trotter theorem bounds the number of `k`-rich lines by `O(n² / k³ + n /
k)`, which is `O(n² / k³)` for `k ≤ n^{1/2}`; erdosproblems.com/1069 lists the problem as solved by
Szemerédi and Trotter. Source: T. F. Bloom, Erdős Problems, Problem #1069,
https://www.erdosproblems.com/1069 (status SOLVED); resolution: E. Szemerédi and W. T. Trotter,
Extremal problems in discrete geometry, Combinatorica (1983), 381-392, the number of k-rich lines is
≪ n²/k³ + n/k (erdosproblems.com/1069: proved by Szemerédi and Trotter),
https://doi.org/10.1007/BF02579194.

The proof applies `szemerediTrotter` to the set of `k`-rich lines: each contains at least `k` points,
so `k R ≤ I ≤ C (n ^ (2 / 3) R ^ (2 / 3) + n + R)`, and the three terms are handled separately
(the last one only for `k` above a constant).
-/
theorem richLinesBound_holds : richLinesBound := by
  classical
  obtain ⟨C, hC, hST⟩ := szemerediTrotter
  refine ⟨(6 * C) ^ 3 + 64 * C ^ 3 + 4 * C, fun P k hk hkn => ?_⟩
  let Q : Finset (Plane × Plane) := (P ×ˢ P).filter fun x => x.1 ≠ x.2
  let F : Finset (AffineSubspace ℝ Plane) :=
    (Q.image fun x => line[ℝ, x.1, x.2]).filter fun ℓ => k ≤ (P.filter (· ∈ ℓ)).card
  have hF : richLines P k = ↑F := by
    ext ℓ
    simp only [richLines, Set.mem_ofPred_eq, F, Q, Finset.coe_filter, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product, ncard_inter_eq]
    constructor
    · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hk'⟩
      exact ⟨⟨(p, q), ⟨⟨hp, hq⟩, hpq⟩, rfl⟩, hk'⟩
    · rintro ⟨⟨⟨p, q⟩, ⟨⟨hp, hq⟩, hpq⟩, rfl⟩, hk'⟩
      exact ⟨⟨p, hp, q, hq, hpq, rfl⟩, hk'⟩
  have hRcard : (richLines P k).ncard = F.card := by rw [hF, Set.ncard_coe_finset]
  have hline : ∀ ℓ ∈ F, ∃ a b : Plane, a ≠ b ∧ ℓ = affineSpan ℝ ({a, b} : Set Plane) := by
    intro ℓ hℓ
    obtain ⟨hℓ1, -⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hℓ1
    exact ⟨p, q, (Finset.mem_filter.mp hpq).2, rfl⟩
  have hRn : (F.card : ℝ) ≤ (P.card : ℝ) ^ 2 := by
    have h1 : F.card ≤ Q.card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    have h2 : Q.card ≤ P.card * P.card :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_product])
    exact_mod_cast (h1.trans h2).trans_eq (sq _).symm
  have hcount : k * F.card ≤ ((P.product F).filter fun x => x.1 ∈ x.2).card :=
    incidence_ge P F k fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2
  have hI := hST P F hline
  try simp only at hI
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkn' : (k : ℝ) ^ 2 ≤ P.card := (Real.le_sqrt' hkpos).mp hkn
  have hmain : (k : ℝ) * F.card ≤ C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (F.card : ℝ) ^ (2 / 3 : ℝ) +
      P.card + F.card) :=
    le_trans (by exact_mod_cast hcount) hI
  rw [hRcard]
  exact rich_real C hC P.card F.card k (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hk) hkn' hRn hmain

end MathlibExt.Geometry.RichLinesSzemerediTrotterErdosProblem1069Wanted
