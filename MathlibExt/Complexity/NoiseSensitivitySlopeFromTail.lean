/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real
open scoped BigOperators

private lemma roots (L : ℕ) : (∑ j ∈ range L,1/sqrt (j+1:ℝ)) ≤ 2*sqrt L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,Nat.cast_succ]; have pos : 0<sqrt (L+1:ℝ) := by positivity
    have u := sq_sqrt (by positivity : 0≤(L:ℝ))
    have v := sq_sqrt (by positivity : 0≤(L+1:ℝ))
    have b : 1/sqrt (L+1:ℝ) ≤ 2*(sqrt (L+1:ℝ)-sqrt L) := by
      apply (div_le_iff₀ pos).mpr
      nlinarith only [u,v,sq_nonneg (sqrt (L+1:ℝ)-sqrt L)]
    linarith

/-- **An inverse-square-root Fourier tail controls the slope of noise sensitivity.**
Suppose the squared Walsh weight at degrees at least $k$ is at most $C/\sqrt k$ for
every positive integer $k$. With independent bit flips of rate $0<d\le1/2$, the
derivative of noise sensitivity is nonnegative and at most $2C/\sqrt d$. Here noise
sensitivity is half of one minus stability at correlation $1-2d$. The spectral-tail
hypothesis is explicit, so the comparison applies beyond threshold scores.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.39, p. 139, which asks for the noise-sensitivity slope bound
for threshold functions and suggests using their inverse-square-root Fourier-tail estimate. The
transfer is proved here with an explicit universal constant for every sign score satisfying that
tail estimate; no halfspace tail theorem is reproved. -/
theorem noise_sensitivity_slope_from_tail {n : ℕ} (f : BoolCube n → ℝ) (hf : ∀ x, |f x| = 1)
    (C : ℝ) (hC : 0 ≤ C) (tail : ∀ k : ℕ, 0 < k →
      (∑ S with k ≤ S.card, boolFourierCoeff n f S ^ 2) ≤ C / sqrt k) {d : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1/2) :
    let N := fun t : ℝ => (1-boolNoiseStab (1-2*t) f)/2
    N 0 = 0 ∧ 0 ≤ deriv N d ∧ deriv N d ≤ 2*C/sqrt d := by
  intro N; let w S := boolFourierCoeff n f S ^ 2; let r := 1-2*d
  have rn : 0 ≤ r := by dsimp [r]; linarith
  have r1 : r < 1 := by dsimp [r]; linarith
  have val : deriv N d = ∑ S, (S.card:ℝ)*r^(S.card-1)*w S := by
    have base : HasDerivAt (fun t : ℝ => 1-2*t) (-2) d := by
      convert ((hasDerivAt_id d).const_mul 2).const_sub 1 using 1 <;> simp
    have derivs (S : Finset (Fin n)) := (base.fun_pow (S.card)).mul_const (w S)
    have ds := HasDerivAt.fun_sum (u := univ) fun S _ => derivs S
    have all := ((ds.const_sub 1).div_const 2).deriv
    dsimp only [N]; simp_rw [boolNoiseStab_eq_sum]; convert all using 1
    rw [← sum_neg_distrib,sum_div]; apply sum_congr rfl; intro S _; dsimp only [r,w]; ring
  refine ⟨?_,by rw [val]; exact sum_nonneg fun S _ => by dsimp only [w]; positivity,?_⟩
  · simp only [N,mul_zero,sub_zero,boolNoiseStab, boolNoiseOp_one]
    have sq x : f x*f x=1 := by rw [← sq, ← sq_abs,hf]; norm_num
    simp [sq]
  · let L := ⌈1/(2*d)⌉₊
    have l1 : 1/(2*d)≤(L:ℝ) := Nat.le_ceil _
    have l2 : (L:ℝ) ≤ 1/d := by
      have lt := Nat.ceil_lt_add_one (by positivity : 0≤1/(2*d))
      change (⌈1/(2*d)⌉₊:ℝ) ≤ 1/d; apply lt.le.trans
      field_simp; linarith
    have factor (k : ℕ) : (k:ℝ)*r^(k-1) ≤ min k L := by
      rw [Nat.cast_min]; apply le_min
      · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ rn r1.le)
      · apply le_trans _ l1; apply (le_div_iff₀ (by positivity)).mpr
        have h : (k:ℝ)*r^(k-1) ≤ ∑ i ∈ range k,r^i := by
          have h := sum_le_sum (s := range k) (g := fun i => r^i) (f := fun _ => r^(k-1))
            (fun i hi => pow_le_pow_of_le_one rn r1.le (by have := mem_range.mp hi; omega))
          simpa using h
        have g := geom_sum_mul_neg r k; have he : 1-r=2*d := by dsimp only [r]; ring
        rw [he] at g
        nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0≤2*d),g,pow_nonneg rn k]
    have count (k : ℕ) : (min k L:ℕ) = ((range L).filter (fun j => j<k)).card := by
      rw [show (range L).filter (fun j => j<k)=range (min k L) by
        ext j; simp [lt_min_iff,and_comm],card_range]
    rw [val]; calc
      _ ≤ ∑ S, (min S.card L:ℕ)*w S := sum_le_sum fun S _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast factor S.card) (sq_nonneg _)
      _ = ∑ j ∈ range L, ∑ S with j+1≤S.card,w S := by
        simp_rw [sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro S _; rw [count]
        simp only [Nat.succ_le_iff, ← sum_filter, sum_const,nsmul_eq_mul]
      _ ≤ ∑ j ∈ range L, C/sqrt (j+1:ℝ) :=
        sum_le_sum fun j _ => by simpa using tail (j+1) (by omega)
      _ ≤ 2*C*sqrt L := by
        have h := mul_le_mul_of_nonneg_left (roots L) hC
        simpa [mul_sum,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h
      _ ≤ 2*C/sqrt d := by rw [div_eq_mul_inv]; gcongr; simpa [sqrt_div] using sqrt_le_sqrt l2

end BooleanCube
