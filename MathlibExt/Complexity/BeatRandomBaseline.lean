/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Hypercontractivity.BonamiLemma
public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma square_mass {I : Type*} [Fintype I] (g : I → ℝ)
    (zero : (𝔼 x, g x) = 0) {B : ℝ} (pos : 0 < 𝔼 x, g x ^ 2)
    (mom : (𝔼 x, g x ^ 4) ≤ B * (𝔼 x, g x ^ 2) ^ 2) :
    1 ≤ 4*B*(𝔼 x, if 0 < g x then (1:ℝ) else 0) := by
  let m := 𝔼 x, g x ^ 2; let u := 𝔼 x, |g x|
  let k x := Real.sqrt |g x|; let t := 𝔼 x, |g x|^3
  have ksq x : k x^2 = |g x| := Real.sq_sqrt (abs_nonneg _)
  have cs := expect_mul_sq_le_sq_mul_sq univ k (fun x => k x * |g x|)
  have a x : k x*(k x*|g x|) = g x ^ 2 := by rw [← mul_assoc, ← sq,ksq, ← sq,sq_abs]
  have b x : (k x*|g x|)^2 = |g x|^3 := by rw [mul_pow,ksq]; ring
  simp only [a,b,ksq] at cs
  have cs2 := expect_mul_sq_le_sq_mul_sq univ (fun x => |g x|) (fun x => g x ^ 2)
  have c x : |g x| *g x ^ 2 = |g x|^3 := by rw [← sq_abs (g x)]; ring
  simp only [c,sq_abs, ← pow_mul] at cs2
  change m^2 ≤ u*t at cs; change t^2 ≤ m*(𝔼 x, g x ^ 4) at cs2
  have p : 0 < m := pos
  have u0 : 0 ≤ u := expect_nonneg fun _ _ => abs_nonneg _
  have bound : m ≤ B*u^2 := by
    have e := pow_le_pow_left₀ (sq_nonneg _) cs 2
    have h := mul_le_mul_of_nonneg_left mom p.le
    have l := mul_le_mul_of_nonneg_left (cs2.trans h) (sq_nonneg u)
    apply le_of_mul_le_mul_left _ (pow_pos p 3); nlinarith only [e,l]
  let ind x : ℝ := if 0 < g x then 1 else 0
  have e x : 2*(g x*ind x) = |g x|+g x := by
    by_cases h : 0 < g x
    · simp [ind,h,abs_of_pos h]; ring
    · simp [ind,h,abs_of_nonpos (le_of_not_gt h)]
  have avg : 2*(𝔼 x, g x*ind x) = u := by
    simp only [mul_expect,e,expect_add_distrib,zero,add_zero,u]
  have h := expect_mul_sq_le_sq_mul_sq univ g ind
  have sqi x : ind x^2 = ind x := by dsimp [ind]; split <;> norm_num
  simp_rw [sqi] at h; change _ ≤ m*(𝔼 x, ind x) at h
  have bpos : 0 ≤ B := by
    by_contra! neg; nlinarith [mul_nonpos_of_nonpos_of_nonneg neg.le (sq_nonneg u)]
  apply le_of_mul_le_mul_left _ p
  change m*1 ≤ m*(4*B*(𝔼 x, ind x))
  have scaled : B*u^2 = 4*B*(𝔼 x, g x*ind x)^2 := by rw [← avg]; ring
  rw [scaled] at bound
  nlinarith only [bound,mul_le_mul_of_nonneg_left h (show 0 ≤ 4*B by positivity)]

/-- **Random assignments beating a low-degree score's mean.** Let $f$ be a real objective
on uniform $n$-bit assignments. Suppose its parity expansion has degree at most $d$ and its
variance is positive. The probability that a random assignment scores strictly above the
mean is at least $1/(4\cdot9^d)$. With $m$ independent tries, the probability that none
beats the mean is at most $(1-1/(4\cdot9^d))^m$. For a weighted sum of Boolean predicates
with at most $d$ variables per predicate and positive variance,
`local_constraints_beat_baseline` proves the first bound.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 9.7, pp. 251–252, gives a two-sided deviation bound; Theorem 9.24,
p. 263, gives the one-sided bound $e^{-2d}/4$ for a nonconstant degree-$d$ score. The
fourth-moment version with $9^{-d}/4$ and its independent-repetition guarantee are proved
here. -/
theorem beat_random_baseline {n d : ℕ} (f : BoolCube n → ℝ) (deg : MultilinearDegreeLE n f d)
    (pos : 0 < 𝔼 x, (f x - (𝔼 y, f y)) ^ 2) (m : ℕ) :
    let μ := 𝔼 x, f x
    let p := 𝔼 x, if μ < f x then (1:ℝ) else 0
    1/(4*9^d) ≤ p ∧ (𝔼 s : Fin m → BoolCube n, if ∀ i, f (s i) ≤ μ then (1:ℝ) else 0) ≤
      (1-1/(4*9^d))^m := by
  classical
  intro μ p; let g x := f x-μ
  have gd : MultilinearDegreeLE n g d := by
    intro S hs; change boolFourierCoeff n (fun x => f x-μ) S = 0
    rw [boolFourierCoeff_sub f (fun _ => μ),deg S hs,boolFourierCoeff_const]
    have ne : S ≠ ∅ := by rintro rfl; simp at hs
    simp [ne]
  have mean : (𝔼 x,g x) = 0 := by simp [g,μ,expect_sub_distrib]
  have lower := square_mass g mean pos (bonami_lemma g gd)
  change _ ≤ _ at lower; simp only [g,sub_pos] at lower
  have pp : 1/(4*9^d) ≤ p := by apply (div_le_iff₀ (by positivity)).mpr; nlinarith only [lower]
  refine ⟨pp,?_⟩; let A := univ.filter fun x => f x ≤ μ
  have eq : univ.filter (fun s : Fin m → BoolCube n => ∀ i, f (s i) ≤ μ) =
      Fintype.piFinset (fun _ : Fin m => A) := by ext; simp [A]
  have sum : (A.card:ℝ)/Fintype.card (BoolCube n) = 1-p := by
    have same : A = (univ.filter fun x => μ < f x)ᶜ := by ext; simp [A]
    rw [same]; dsimp [p]; rw [Fintype.expect_eq_sum_div_card,sum_boole]
    have h : (((univ.filter fun x => μ < f x)ᶜ.card:ℕ):ℝ) + (univ.filter fun x => μ < f x).card =
        Fintype.card (BoolCube n) := by
          exact_mod_cast card_compl_add_card (univ.filter fun x => μ < f x)
    field_simp; linarith
  rw [Fintype.expect_eq_sum_div_card,sum_boole,eq,Fintype.card_piFinset_const,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_pow, ← div_pow,sum]
  apply pow_le_pow_left₀ _ (by linarith only [pp]); rw [← sum]; positivity

/-- **Above-average search for bounded-arity constraints.** On uniform $n$-bit inputs, sum a
finite list of weighted Boolean predicates. Predicate $i$ depends only on a specified set
of at most $d$ positions; weights are real. If the score has positive variance, at least a
$1/(4\cdot9^d)$ fraction of assignments strictly exceed its mean. No promise about the gap
between the mean and the optimum is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 9.24, p. 263, gives a one-sided bound for nonconstant real
low-degree functions. The displayed $9^{-d}/4$ bound for a sum of weighted bounded-arity
constraints is proved here. -/
theorem local_constraints_beat_baseline {n d r : ℕ} (K : Fin r → Finset (Fin n))
    (arity : ∀ j, (K j).card ≤ d) (pred : Fin r → BoolCube n → Bool) (w : Fin r → ℝ)
    (locality : ∀ j x y, (∀ i ∈ K j, x i = y i) → pred j x = pred j y) :
    let f := fun x => ∑ j, if pred j x then w j else 0
    (0 < 𝔼 x, (f x - (𝔼 y, f y)) ^ 2) →
      1 / (4 * 9 ^ d) ≤ 𝔼 x, if (𝔼 y, f y) < f x then (1:ℝ) else 0 := by
  classical
  intro f pos; apply (beat_random_baseline f ?_ pos 1).1
  intro S large
  let term j x := if pred j x then w j else 0
  have zero j : boolFourierCoeff n (term j) S = 0 := by
    obtain ⟨i,hi,hk⟩ := Finset.not_subset.mp (fun h =>
      large.not_ge ((card_le_card h).trans (arity j)))
    have fixed : (fun x => term j (flipCoord x i)) = term j := by
      funext x; dsimp only [term]; rw [locality j (flipCoord x i) x (fun t ht =>
        flipCoord_apply_of_ne x (fun e => hk (e ▸ ht)))]
    have eq := boolFourierCoeff_comp_flipCoord (term j) i S; rw [fixed,ite_eq_left hi] at eq
    linarith
  rw [boolFourierCoeff_eq_expect]; change (𝔼 x, (∑ j, term j x) * cubeChi n S x) = 0
  simp only [sum_mul,expect_sum_comm, ← boolFourierCoeff_eq_expect,zero,sum_const_zero]

end BooleanCube
