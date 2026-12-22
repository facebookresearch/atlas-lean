/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A signed integer grid for the unit ℓ¹ ball
-/

public section

namespace InformationTheory

open scoped BigOperators

private abbrev GridLetter (d : ℕ) := Option (Fin d × Bool)

private def gridSigned (negative : Bool) (n : ℕ) : ℤ :=
  if negative then -(n : ℤ) else (n : ℤ)

private def gridStep {d : ℕ} : GridLetter d → Fin d → ℤ
  | none, _ => 0
  | some (j, b), i => if i = j then gridSigned b 1 else 0

private def gridRead {d k : ℕ} (w : Fin k → GridLetter d) (i : Fin d) : ℤ :=
  ∑ r, gridStep (w r) i

private lemma grid_has_sign (v : ℤ) :
    ∃ b : Bool, gridSigned b v.natAbs = v := by
  cases v with
  | ofNat n => exact ⟨false, rfl⟩
  | negSucc n => exact ⟨true, rfl⟩

private lemma grid_signed_natAbs (b : Bool) (n : ℕ) :
    (gridSigned b n).natAbs = n := by
  cases b <;> simp [gridSigned]

-- Realize prescribed signed multiplicities, padding unused positions with blanks.
private lemma grid_encode {d : ℕ} (b : Fin d → Bool) (k : ℕ)
    (m : Fin d → ℕ) (hm : (∑ i, m i) ≤ k) :
    ∃ w : Fin k → GridLetter d, ∀ i, gridRead w i = gridSigned (b i) (m i) := by
  classical
  induction k generalizing m with
  | zero =>
      refine ⟨fun _ => none, fun i => ?_⟩
      have hi : m i ≤ ∑ j, m j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
      have hz : m i = 0 := by omega
      simp [gridRead, gridSigned, hz]
  | succ k ih =>
      by_cases h : ∃ j, 0 < m j
      · obtain ⟨j, hj⟩ := h
        let t : Fin d → ℕ := fun i => if i = j then m i - 1 else m i
        have htotal : (∑ i, t i) + 1 = ∑ i, m i := by
          calc
            (∑ i, t i) + 1 =
                ∑ i, (t i + if i = j then 1 else 0) := by
                  simp [Finset.sum_add_distrib]
            _ = ∑ i, m i := by
                  apply Finset.sum_congr rfl
                  intro i _
                  by_cases hij : i = j
                  · subst i
                    simp [t]; omega
                  · simp [t, hij]
        obtain ⟨w, hw⟩ := ih t (by omega)
        refine ⟨Fin.cons (some (j, b j)) w, fun i => ?_⟩
        rw [gridRead, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        change gridStep (some (j, b j)) i + gridRead w i = _
        rw [hw i]
        by_cases hij : i = j
        · subst i
          cases b j <;> simp [gridStep, gridSigned, t] <;> omega
        · simp [gridStep, t, hij]
      · refine ⟨fun _ => none, fun i => ?_⟩
        have hi : ¬ 0 < m i := fun hpos => h ⟨i, hpos⟩
        have hz : m i = 0 := by omega
        simp [gridRead, gridStep, gridSigned, hz]

-- Here a is the rounded magnitude. Work with its nonnegative residual
-- before restoring the sign, so the estimate has no dimension factor.
private lemma grid_round_sq (K u : ℝ) (a : ℕ) (hK : 0 < K)
    (hlo : (a : ℝ) ≤ K * |u|) (hhi : K * |u| < (a : ℝ) + 1) :
    (u - (gridSigned (decide (u < 0)) a : ℝ) / K) ^ 2 ≤ |u| / K := by
  let r : ℝ := |u| - (a : ℝ) / K
  have hr0 : 0 ≤ r := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hK).2
    simpa [mul_comm] using hlo
  have hrK : r ≤ 1 / K := by
    change |u| - (a : ℝ) / K ≤ 1 / K
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hK]
    simpa [mul_comm, add_comm] using hhi.le
  have hru : r ≤ |u| :=
    sub_le_self _ (div_nonneg (Nat.cast_nonneg a) hK.le)
  calc
    (u - (gridSigned (decide (u < 0)) a : ℝ) / K) ^ 2 = r ^ 2 := by
      by_cases hu : u < 0
      · simp [gridSigned, hu, r, abs_of_neg hu]; ring
      · simp [gridSigned, hu, r, abs_of_nonneg (le_of_not_gt hu)]
    _ = r * r := pow_two _
    _ ≤ |u| * (1 / K) := mul_le_mul hru hrK hr0 (abs_nonneg u)
    _ = |u| / K := by simp [div_eq_mul_inv]

/-- **Signed lattice cover of the real unit $\ell_1$ ball.**
For every dimension $d$ and positive integer $k$, the integer vectors of total
absolute value at most $k$ form a codebook of cardinality at most $(2d+1)^k$.
For each real vector of total absolute value at most one, rounding each scaled
coordinate $kx_i$ toward zero gives a codeword $z$ with
$\sum_i (x_i-z_i/k)^2\le 1/k$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, proof of Theorem 27.7, (27.17), p. 530, uses coordinate quantization into
an integer ball and a support-size count. The inward rounding at reciprocal integer mesh, its
error constant and the coarser ordered-word count are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem signed_grid_entropy_cover (d k : ℕ) (hk : 0 < k) :
    ∃ C : Finset (Fin d → ℤ),
      C.card ≤ (2 * d + 1) ^ k ∧
      (∀ z : Fin d → ℤ, z ∈ C ↔ (∑ i, (z i).natAbs) ≤ k) ∧
      ∀ x : Fin d → ℝ, (∑ i, |x i|) ≤ 1 →
        ∃ z ∈ C,
          (∀ i, z i =
            if x i < 0 then -(⌊(k : ℝ) * |x i|⌋₊ : ℤ)
            else (⌊(k : ℝ) * |x i|⌋₊ : ℤ)) ∧
          (∑ i, (x i - (z i : ℝ) / (k : ℝ)) ^ 2) ≤ 1 / (k : ℝ) := by
  classical
  let U : Finset (Fin d → ℤ) :=
    Finset.univ.image (fun w : Fin k → GridLetter d => gridRead w)
  let C := U.filter (fun z => (∑ i, (z i).natAbs) ≤ k)
  have hmem (z : Fin d → ℤ) : z ∈ C ↔ (∑ i, (z i).natAbs) ≤ k := by
    constructor
    · intro hz
      exact (Finset.mem_filter.mp hz).2
    · intro hz
      choose b hb using fun i : Fin d => grid_has_sign (z i)
      obtain ⟨w, hw⟩ := grid_encode b k (fun i => (z i).natAbs) hz
      have heq : gridRead w = z := funext fun i => (hw i).trans (hb i)
      have hU : z ∈ U :=
        Finset.mem_image.mpr ⟨w, Finset.mem_univ _, heq⟩
      exact Finset.mem_filter.mpr ⟨hU, hz⟩
  refine ⟨C, ?_, hmem, ?_⟩
  · calc
      C.card ≤ U.card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin k → GridLetter d)).card :=
        Finset.card_image_le
      _ = (2 * d + 1) ^ k := by
        simp [GridLetter, Nat.mul_comm, Nat.add_comm]
  · intro x hx
    have hK : 0 < (k : ℝ) := by exact_mod_cast hk
    let m : Fin d → ℕ := fun i => ⌊(k : ℝ) * |x i|⌋₊
    let b : Fin d → Bool := fun i => decide (x i < 0)
    let z : Fin d → ℤ := fun i => gridSigned (b i) (m i)
    have hlo (i : Fin d) : (m i : ℝ) ≤ (k : ℝ) * |x i| :=
      Nat.floor_le (mul_nonneg hK.le (abs_nonneg _))
    have hhi (i : Fin d) : (k : ℝ) * |x i| < (m i : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hmassR : (∑ i, (m i : ℝ)) ≤ (k : ℝ) := by
      calc
        (∑ i, (m i : ℝ)) ≤ ∑ i, (k : ℝ) * |x i| :=
          Finset.sum_le_sum fun i _ => hlo i
        _ = (k : ℝ) * ∑ i, |x i| := by rw [Finset.mul_sum]
        _ ≤ (k : ℝ) := by simpa using mul_le_mul_of_nonneg_left hx hK.le
    have hmass : (∑ i, m i) ≤ k := by
      have hc : ((∑ i, m i : ℕ) : ℝ) ≤ (k : ℝ) := by
        simpa only [Nat.cast_sum] using hmassR
      exact_mod_cast hc
    have hzC : z ∈ C := (hmem z).2 (by
      simpa only [z, grid_signed_natAbs] using hmass)
    refine ⟨z, hzC, ?_, ?_⟩
    · intro i
      by_cases hi : x i < 0 <;> simp [z, b, m, gridSigned, hi]
    · calc
        (∑ i, (x i - (z i : ℝ) / (k : ℝ)) ^ 2)
            ≤ ∑ i, |x i| / (k : ℝ) :=
          Finset.sum_le_sum fun i _ =>
            grid_round_sq (k : ℝ) (x i) (m i) hK (hlo i) (hhi i)
        _ = (∑ i, |x i|) / (k : ℝ) := by rw [Finset.sum_div]
        _ ≤ 1 / (k : ℝ) := div_le_div_of_nonneg_right hx hK.le

end InformationTheory
