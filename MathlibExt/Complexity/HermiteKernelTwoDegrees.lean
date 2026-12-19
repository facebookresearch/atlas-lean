/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Analysis
open Polynomial Finset
open scoped Polynomial

private lemma lower (n : ℕ) : derivative (hermite (n+1)) = (n+1 : ℕ) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n+1),derivative_sub,derivative_mul,derivative_X,one_mul, ih,
      derivative_natCast_mul,hermite_succ n]; push_cast; ring

/-- **Two consecutive Hermite polynomials determine the finite Hermite kernel.**
Let $H_j$ be the probabilists' Hermite polynomials, $m$ a natural number and $y$ a real
number. Put $K_m(x,y)=\sum_{j=0}^m H_j(x)H_j(y)/j!$ and, for fixed $y$,
$F_y(x)=(H_{m+1}(x)H_m(y)-H_m(x)H_{m+1}(y))/m!$. Then $(x-y)K_m(x,y)=F_y(x)$ for every real
$x$, so $K_m(x,y)=F_y(x)/(x-y)$ when $x\ne y$. On the diagonal, $K_m(y,y)=F_y'(y)$, the derivative
of $F_y$ with respect to $x$ at $x=y$, and $K_m(y,y)\ge1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.10(a–b), pp. 370–371, asks for differentiation and the
three-term recurrence of the probabilists' Hermite polynomials; Definition 11.29, p. 338, fixes
the normalization. The finite Christoffel–Darboux kernel identity, its diagonal Wronskian and
positivity are proved here. -/
theorem hermite_kernel_two_degrees (m : ℕ) (y : ℝ) :
    let H := fun j (x : ℝ) => aeval x (hermite j)
    let K := fun x => ∑ j ∈ range (m+1), H j x * H j y / j.factorial
    (∀ x : ℝ, (x-y)*K x = (H (m+1) x * H m y - H m x * H (m+1) y) / m.factorial) ∧
      K y = (deriv (H (m+1)) y * H m y - deriv (H m) y * H (m+1) y) / m.factorial ∧
      1 ≤ K y := by
  intro H K
  have recur (n : ℕ) (x : ℝ) : H (n+2) x = x*H (n+1) x-(n+1)*H n x := by
    dsimp only [H]; rw [hermite_succ (n+1),lower]; simp
  have cd n (x : ℝ) : (x-y)*(∑ j ∈ range (n+1), H j x*H j y/j.factorial) =
      (H (n+1) x*H n y - H n x*H (n+1) y)/n.factorial := by
    induction n with
    | zero => simp [H]
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih,recur,recur,Nat.factorial_succ]; push_cast; field_simp; ring
  have der (j : ℕ) : HasDerivAt (H j) (deriv (H j) y) y :=
    ((hermite j).hasDerivAt_aeval y).differentiableAt.hasDerivAt
  have dk : DifferentiableAt ℝ K y := by
    apply DifferentiableAt.fun_sum; intro j _
    exact (((der j).mul_const _).div_const _).differentiableAt
  have lin : HasDerivAt (fun x : ℝ => x-y) 1 y := (hasDerivAt_id y).sub_const y
  have lhs := (lin.mul dk.hasDerivAt).deriv
  have rhs := ((((der (m+1)).mul_const (H m y)).sub ((der m).mul_const (H (m+1) y))).div_const
    (m.factorial:ℝ)).deriv
  have eq : (fun x : ℝ => (x-y)*K x) = fun x => (H (m+1) x*H m y-H m x*H (m+1) y)/m.factorial :=
    funext (cd m)
  have eval := congrArg (fun f : ℝ → ℝ => deriv f y) eq
  simp only [Pi.mul_def] at lhs
  simp only [Pi.sub_def] at rhs
  rw [lhs,rhs] at eval
  refine ⟨cd m,by simpa using eval,?_⟩
  have bound := single_le_sum (s := range (m+1)) (f := fun j => H j y*H j y/(j.factorial:ℝ))
    (fun j _ => div_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)) (mem_range.mpr (Nat.succ_pos m))
  simpa [H,K,hermite_zero] using bound

end MathlibExt.Analysis
