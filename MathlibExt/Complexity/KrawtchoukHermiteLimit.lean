/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BinaryKrawtchoukOrthogonality
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.InformationTheory
open Polynomial Real Filter Asymptotics
open scoped Topology

private lemma lowerHermite (j : ℕ) : derivative (hermite (j+1)) = C (j+1:ℤ) * hermite j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [hermite_succ (j+1),derivative_sub,derivative_mul,derivative_X,one_mul,ih,
      derivative_C_mul, ← mul_assoc, mul_comm X (C _),mul_assoc,add_sub_assoc,
      ← mul_sub, ← hermite_succ]
    push_cast; simp only [map_add,map_one]; ring

/-- **Fixed binary Krawtchouk modes converge to normalized Hermite modes.**
Fix a degree $j$ and a real argument $z$. Evaluate the rational binary Krawtchouk
polynomial of order $j$ at $(n-z\sqrt n)/2$, allowing nonintegral arguments, and divide
by $\sqrt{\binom nj}$. Its limit as the cube dimension grows is $H_j(z)/\sqrt{j!}$,
where $H_j$ is the monic probabilists' Hermite polynomial.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.14, pp. 371–372, which asks for the Gaussian-scale limit of
each fixed binary Krawtchouk mode with binomial normalization. The limit is proved here for the
rational polynomials evaluated on the real line. -/
theorem krawtchouk_hermite_limit (j : ℕ) (z : ℝ) :
    Tendsto (fun n : ℕ => aeval (((n:ℝ)-z*sqrt n)/2) (binaryKrawtchouk n j) / sqrt (n.choose j))
      atTop (𝓝 (aeval z (hermite j) / sqrt j.factorial)) := by
  let x (n : ℕ) := ((n:ℝ)-z*sqrt n)/2
  let K (j n : ℕ) : ℝ := aeval (x n) (binaryKrawtchouk n j)
  let A (j n : ℕ) := (j.factorial:ℝ) * K j n / (sqrt n)^j
  let H (j : ℕ) : ℝ := aeval z (hermite j)
  have hrec k : H (k+2) = z*H (k+1)-(k+1:ℝ)*H k := by
    dsimp [H]; rw [hermite_succ (k+1),lowerHermite]; simp
  have step (k n : ℕ) (hn : 0<n) :
      A (k+2) n = z*A (k+1) n-(k+1:ℝ)*(1-k/(n:ℝ))*A k n := by
    have eq := congrArg (fun t : ℚ[X] => (aeval (x n) t : ℝ))
      (binaryKrawtchouk_recurrence n (k := k+1) (by omega))
    simp only [map_mul,map_sub,aeval_C,map_ofNat,aeval_X,Nat.add_sub_cancel] at eq
    push_cast at eq; change ((k:ℝ)+1+1)*K (k+2) n =
      ((n:ℝ)-2*x n)*K (k+1) n-((n:ℝ)-(k+1)+1)*K k n at eq
    have s : (sqrt n)^2=(n:ℝ) := sq_sqrt (Nat.cast_nonneg n)
    have sp : 0<sqrt n := by positivity
    dsimp only [x] at eq; dsimp only [A]
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
    rw [pow_succ (sqrt n) (k+1),pow_succ (sqrt n) k]
    field_simp [sp.ne',show (n:ℝ)≠0 by positivity]
    ring_nf at eq ⊢; rw [s]; linear_combination (n:ℝ)*eq
  have lim (k : ℕ) : Tendsto (A k) atTop (𝓝 (H k)) := by
    induction k using Nat.twoStepInduction with
    | zero => simp [A,K,H,binaryKrawtchouk_zero]
    | one =>
      have eq : A 1 =ᶠ[atTop] fun _ => z := by
        filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
        dsimp [A,K,x]; simp [binaryKrawtchouk_one,map_ofNat]; field_simp; ring
      simpa [H] using (tendsto_const_nhds (x := z)).congr' eq.symm
    | more k h₀ h₁ =>
      have frac : Tendsto (fun n : ℕ => (k:ℝ)/n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have factors := ((tendsto_const_nhds (x := (1:ℝ))).sub frac).const_mul (k+1:ℝ)
      have t := (h₁.const_mul z).sub (factors.mul h₀)
      rw [hrec]; simp only [sub_zero,mul_one] at t; apply t.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact (step k n hn).symm
  have ne : ∀ᶠ n : ℕ in atTop, (n:ℝ)^j / j.factorial ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using by positivity
  have t := (isEquivalent_iff_tendsto_one ne).mp (isEquivalent_choose j)
  have sm : Tendsto (fun n : ℕ => sqrt ((n.choose j:ℝ)/((n:ℝ)^j/j.factorial))) atTop (𝓝 1) := by
    simpa using t.sqrt
  have jf : 0<(j.factorial:ℝ) := by positivity
  have result := (lim j).div ((tendsto_const_nhds (x := sqrt (j.factorial:ℝ))).mul sm)
    (by positivity : sqrt (j.factorial:ℝ)*1≠0)
  simp only [mul_one] at result; apply result.congr'
  filter_upwards [eventually_ge_atTop j,eventually_gt_atTop (0:ℕ)] with n hj hn
  have cp := Nat.choose_pos hj; dsimp only [A,K,x,Pi.div_apply];
  have pw k : sqrt ((n:ℝ)^k) = (sqrt n)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,sqrt_mul (by positivity),ih,pow_succ]
  rw [sqrt_div (by positivity),sqrt_div (by positivity),pw]
  field_simp; rw [sq_sqrt jf.le,mul_comm]

end MathlibExt.InformationTheory
