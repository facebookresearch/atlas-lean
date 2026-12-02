/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A uniform lower bound for Turán's pure power sums

Apply the signed Newton identities to the entries other than the initial `1`. If all
the power sums are small, the norm of each prefix sum of the coefficients controls
the sum of their norms. The first coefficient past the degree then gives a
contradiction. For the corresponding Newton identities, see Biró, *An improved
estimate in a power sum problem of Turán*, Indag. Math. 11 (2000), (3)–(4).
-/

open scoped BigOperators
open Finset Finset.HasAntidiagonal

namespace MathlibExt.Analysis.TuranPowerSumLowerBoundErdosProblem519Wanted

private lemma signed_newton {n : ℕ} (z : Fin (n + 1) → ℂ) (hz : z 0 = 1) (k : ℕ) :
    let b (j : ℕ) := (-1 : ℂ) ^ j *
      MvPolynomial.aeval (fun i : Fin n => z i.succ) (MvPolynomial.esymm (Fin n) ℂ j)
    (k : ℂ) * b k - ∑ j ∈ range k, b j =
      -(∑ j ∈ range k, b j * ∑ i : Fin (n + 1), z i ^ (k - j)) := by
  let b (j : ℕ) := (-1 : ℂ) ^ j *
    MvPolynomial.aeval (fun i : Fin n => z i.succ) (MvPolynomial.esymm (Fin n) ℂ j)
  change (k : ℂ) * b k - ∑ j ∈ range k, b j = _
  have h := congrArg (MvPolynomial.aeval (R := ℂ) (fun i : Fin n => z i.succ))
    (MvPolynomial.mul_esymm_eq_sum (Fin n) ℂ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at h
  have hpsum (j : ℕ) :
      MvPolynomial.aeval (fun i : Fin n => z i.succ) (MvPolynomial.psum (Fin n) ℂ j) =
        (∑ i : Fin (n + 1), z i ^ j) - 1 := by
    rw [Fin.sum_univ_succ]
    simp [MvPolynomial.psum, hz]
  simp_rw [hpsum] at h
  have hs : (-1 : ℂ) ^ k * (-1) ^ (k + 1) = -1 := by
    rw [← pow_add]
    exact Odd.neg_one_pow ⟨k, by omega⟩
  have hIdx :
      (∑ a ∈ (antidiagonal k).filter (fun a => a.1 < k),
        b a.1 * ((∑ i : Fin (n + 1), z i ^ a.2) - 1)) =
        ∑ j ∈ range k, b j * ((∑ i : Fin (n + 1), z i ^ (k - j)) - 1) := by
    refine sum_nbij' Prod.fst (fun j => (j, k - j)) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact mem_range.mpr (mem_filter.mp ha).2
    · intro j hj
      have hjk := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_antidiagonal.mpr (by omega), hjk⟩
    · intro a ha
      have ha' := mem_antidiagonal.mp (mem_filter.mp ha).1
      exact Prod.ext rfl (by omega)
    · intro j _
      rfl
    · intro a ha
      have ha' := mem_antidiagonal.mp (mem_filter.mp ha).1
      rw [show k - a.1 = a.2 by omega]
  calc
    (k : ℂ) * b k - ∑ j ∈ range k, b j =
        (-1 : ℂ) ^ k * ((k : ℂ) *
          MvPolynomial.aeval (fun i : Fin n => z i.succ) (MvPolynomial.esymm (Fin n) ℂ k)) -
          ∑ j ∈ range k, b j := by simp only [b]; ring
    _ = - (∑ j ∈ range k, b j * ((∑ i : Fin (n + 1), z i ^ (k - j)) - 1)) -
          ∑ j ∈ range k, b j := by
      rw [h, ← mul_assoc, hs, neg_one_mul]
      rw [hIdx]
    _ = _ := by simp only [mul_sub, mul_one, sum_sub_distrib]; ring

private lemma complex_norm_one : ‖(1 : ℂ)‖ = 1 := by
  simpa only [Nat.cast_one] using Complex.norm_natCast 1

private lemma prefix_cancellation_bound {N : ℕ} (b : ℕ → ℂ) (hb0 : b 0 = 1)
    (h : ∀ k, 1 ≤ k → k ≤ N →
      ‖(k : ℂ) * b k - ∑ j ∈ range k, b j‖ ≤ (1 / 6 : ℝ) * ∑ j ∈ range k, ‖b j‖) :
    ∀ k, k ≤ N → (∑ j ∈ range (k + 1), ‖b j‖) ≤ 2 * ‖∑ j ∈ range (k + 1), b j‖ := by
  intro k
  induction k with
  | zero => intro _; norm_num [hb0, complex_norm_one]
  | succ k ih =>
    intro hk
    let t := k + 1
    let c : ℂ := ∑ j ∈ range t, b j
    let s : ℝ := ∑ j ∈ range t, ‖b j‖
    have ht : (0 : ℝ) < t := by positivity
    have htc : ‖(t : ℂ)‖ = (t : ℝ) := Complex.norm_natCast t
    have hb := h t (by dsimp [t]; omega) hk
    change ‖(t : ℂ) * b t - c‖ ≤ (1 / 6 : ℝ) * s at hb
    have ih' : s ≤ 2 * ‖c‖ := ih (by omega)
    have hu : (t : ℝ) * ‖b t‖ ≤ ‖c‖ + (1 / 6 : ℝ) * s := by
      calc
        _ = ‖(t : ℂ) * b t‖ := by rw [Complex.norm_mul, htc]
        _ ≤ ‖(t : ℂ) * b t - c‖ + ‖c‖ := by
          simpa only [sub_add_cancel] using norm_add_le ((t : ℂ) * b t - c) c
        _ ≤ _ := by linarith only [hb]
    have hl : ((t : ℝ) + 1) * ‖c‖ ≤
        (t : ℝ) * ‖c + b t‖ + (1 / 6 : ℝ) * s := by
      calc
        _ = ‖((t : ℂ) + 1) * c‖ := by
          have htn : ‖(t : ℂ) + 1‖ = (t : ℝ) + 1 := by
            simpa only [Nat.cast_succ] using Complex.norm_natCast (t + 1)
          rw [Complex.norm_mul, htn]
        _ = ‖(t : ℂ) * (c + b t) - ((t : ℂ) * b t - c)‖ := by ring_nf
        _ ≤ ‖(t : ℂ) * (c + b t)‖ + ‖(t : ℂ) * b t - c‖ := norm_sub_le _ _
        _ ≤ _ := by rw [Complex.norm_mul, htc]; linarith only [hb]
    have hv : (t : ℝ) * (s + ‖b t‖) ≤ (t : ℝ) * (2 * ‖c + b t‖) := by
      have hst := mul_le_mul_of_nonneg_left ih' ht.le
      linarith only [hst, hu, hl, ih']
    have he := le_of_mul_le_mul_left hv ht
    change (∑ j ∈ range (t + 1), ‖b j‖) ≤ 2 * ‖∑ j ∈ range (t + 1), b j‖
    simpa only [sum_range_succ, c, s] using he

private lemma exists_large_power_sum {n : ℕ} (z : Fin (n + 1) → ℂ) (hz : z 0 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧ (1 / 6 : ℝ) < ‖∑ i, z i ^ k‖ := by
  by_contra! h
  let b (j : ℕ) := (-1 : ℂ) ^ j *
    MvPolynomial.aeval (fun i : Fin n => z i.succ) (MvPolynomial.esymm (Fin n) ℂ j)
  have hb0 : b 0 = 1 := by simp [b]
  have hbN : b (n + 1) = 0 := by
    dsimp only [b]
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Multiset.esymm_of_card_lt (by simp),
      mul_zero]
  have he (k : ℕ) (_hk : 1 ≤ k) (hkN : k ≤ n + 1) :
      ‖(k : ℂ) * b k - ∑ j ∈ range k, b j‖ ≤ (1 / 6 : ℝ) * ∑ j ∈ range k, ‖b j‖ := by
    have h0 := signed_newton z hz k
    change (k : ℂ) * b k - ∑ j ∈ range k, b j =
      -(∑ j ∈ range k, b j * ∑ i : Fin (n + 1), z i ^ (k - j)) at h0
    rw [h0, norm_neg, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [Complex.norm_mul, mul_comm (1 / 6 : ℝ)]
    have hj0 := mem_range.mp hj
    exact mul_le_mul_of_nonneg_left (h (k - j) (by omega) (by omega)) (norm_nonneg _)
  let s : ℝ := ∑ j ∈ range (n + 1), ‖b j‖
  let c : ℂ := ∑ j ∈ range (n + 1), b j
  have hc : s ≤ 2 * ‖c‖ := prefix_cancellation_bound b hb0 he n (by omega)
  have hn := he (n + 1) (by omega) le_rfl
  change ‖((n + 1 : ℕ) : ℂ) * b (n + 1) - c‖ ≤ (1 / 6 : ℝ) * s at hn
  rw [hbN, mul_zero, zero_sub, norm_neg] at hn
  have hs : 1 ≤ s := by
    rw [← complex_norm_one, ← hb0]
    exact single_le_sum (fun j _ => norm_nonneg (b j)) (mem_range.mpr (by omega : 0 < n + 1))
  linarith only [hc, hn, hs]

@[expose] public section

/-- Erdős Problem 519 (Turán): there is an absolute `c > 0` such that for all complex
`z₀, …, zₙ` with `z₀ = 1`, some `1 ≤ k ≤ n + 1` has `|∑ᵢ zᵢ ^ k| > c`. -/
def powerSumMaxBoundedBelow : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (z : Fin (n + 1) → ℂ), z 0 = 1 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n + 1 ∧ c < ‖∑ i, z i ^ k‖

/--
Resolved true: Atkinson proved that `c = 1/6` works; Biró improved this to `1/2` and then to an
absolute constant above `1/2`. Source: T. F. Bloom, Erdős Problems, Problem #519,
https://www.erdosproblems.com/519 (status PROVED (LEAN)); resolution: F. V. Atkinson, On sums of
powers of complex numbers, Acta Math. Acad. Sci. Hungar. (1961), 185-188, erdosproblems.com/519:
solved by Atkinson with c = 1/6; Biró later c = 1/2 and some c > 1/2,
https://www.erdosproblems.com/519.
-/
public theorem powerSumMaxBoundedBelow_holds : powerSumMaxBoundedBelow := by
  refine ⟨1 / 6, by norm_num, ?_⟩
  intro n z hz
  exact exists_large_power_sum z hz

end

end MathlibExt.Analysis.TuranPowerSumLowerBoundErdosProblem519Wanted
