/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import MathlibExt.NumberTheory.PrimeCounting.AverageOmegaHFree
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Inverting the squarefree count

## References

* J. Pawlewicz, *Counting Square-Free Numbers*, §1, <https://arxiv.org/pdf/1107.4890v1>.
-/

namespace Nat
open Filter Asymptotics Finset Real

private lemma count_squarefree_error (M : ℕ) :
    |(Nat.count Squarefree (M+1) : ℝ) - (M : ℝ) / (π^2/6)| ≤ 4 * √M := by
  have h := MetaMathlibExt.PowerFreeParity.abs_card_hfree_sub_le 2 (by decide) M (by positivity)
  rw [Nat.floor_natCast, Nat.cast_ofNat, riemannZeta_two] at h
  have he : (Icc 1 M).filter (fun n => ∀ p ∈ n.primeFactors, n.factorization p < 2) =
      (range (M+1)).filter Squarefree := by
    ext n
    simp only [mem_filter, mem_Icc, mem_range]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [squarefree_iff_factorization_le_one hn]
    constructor
    · rintro ⟨⟨_, hM⟩, hp⟩
      refine ⟨by omega, fun p => ?_⟩
      by_cases hpn : p ∈ n.primeFactors
      · exact Nat.le_of_lt_succ (hp p hpn)
      · rw [← n.support_factorization, Finsupp.notMem_support_iff] at hpn; omega
    · rintro ⟨hM,hp⟩; exact ⟨⟨by omega, by omega⟩, fun p _ => Nat.lt_succ_of_le (hp p)⟩
  rw [he, ← count_eq_card_filter_range] at h
  simpa only [Complex.div_ofNat_re, ← Complex.ofReal_pow, Complex.ofReal_re] using h

/-- **The $n$th squarefree integer.** With the first squarefree integer indexed by $1$, the
$n$th one equals $(\pi^2/6)n+O(\sqrt n)$ as $n\to\infty$.

Source: J. Pawlewicz, *Counting Square-Free Numbers*, §1, p. 1, first displayed asymptotic,
<https://arxiv.org/pdf/1107.4890v1>. The source states $S(x)=(6/\pi^2)x+O(\sqrt x)$ for the count
of positive squarefree integers. The one-based formula for the $n$th squarefree integer is derived
here by taking $x$ to be that integer and inverting this estimate. -/
public theorem nth_squarefree_error_isBigO :
    (fun n : ℕ => (nth Squarefree (n-1) : ℝ) - (π^2/6)*n) =O[atTop]
      (fun n : ℕ => √(n : ℝ)) := by
  have hsub : Set.ofPred Nat.Prime ⊆ Set.ofPred (Squarefree : ℕ → Prop) := by
    intro n hn; exact (show Nat.Prime n from hn).prime.squarefree
  have hi := Set.Infinite.mono hsub infinite_setOfPred_prime
  let t : ℝ := π^2/6
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₃ : t ≤ 3 := by
    dsimp [t]
    nlinarith [_root_.mul_self_le_mul_self Real.pi_pos.le Real.pi_lt_four.le]
  apply isBigO_iff.mpr
  refine ⟨288, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  let q := nth Squarefree (n-1)
  have hc := count_nth_succ_of_infinite hi (n-1)
  change count Squarefree (q+1) = _ at hc
  rw [Nat.sub_add_cancel hn] at hc
  have he := count_squarefree_error q
  rw [hc] at he
  change |(n : ℝ) - q/t| ≤ 4 * √q at he
  have he' : |(q : ℝ) - t*n| ≤ 4*t*√q := by
    calc
      |(q : ℝ) - t*n| = |t| * |(n : ℝ) - q/t| := by
        rw [← abs_mul, mul_sub, show t * ((q : ℝ)/t) = q by field_simp, abs_sub_comm]
      _ ≤ 4*t*√q := by simpa [abs_of_pos ht, mul_left_comm, mul_assoc, mul_comm] using
          (mul_le_mul_of_nonneg_left he ht.le)
  have hq := (abs_le.mp he').2
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : (1 : ℝ) ≤ √n := by simpa using Real.sqrt_le_sqrt h1
  have hroot : √q ≤ 24*√n := by
    by_contra! h
    have hsq := _root_.mul_self_le_mul_self (by positivity : 0 ≤ 24*√n) h.le
    have hbig : 24 < √q := by linarith
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg q),
      mul_nonneg (sub_nonneg.mpr ht₃) (Nat.cast_nonneg n),
      mul_nonneg (sub_nonneg.mpr ht₃) (Real.sqrt_nonneg (q : ℝ)),
      mul_nonneg (sub_nonneg.mpr hbig.le) (Real.sqrt_nonneg (q : ℝ))]
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact he'.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr ht₃) (Real.sqrt_nonneg (q : ℝ))])

end Nat
