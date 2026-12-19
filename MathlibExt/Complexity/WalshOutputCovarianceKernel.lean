/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Output covariance is the Gram sum of the nonconstant vector Walsh coefficients.**
Let $n\ge0$, let $I$ be a finite index set (possibly empty), and let $f_i$ for $i\in I$ be real
functions on the Boolean cube $\{-1,1\}^n$ with the uniform distribution. Frequencies are the
subsets $S$ of the $n$ input coordinates, and $\hat f_i(S)$ is the Walsh coefficient of $f_i$ at
$S$. Let $C_{ij}=\mathbb E[f_if_j]-\mathbb E[f_i]\,\mathbb E[f_j]$. Then for all $i,j\in I$,
$C_{ij}=\sum_{S\ne\emptyset}\hat f_i(S)\hat f_j(S)$, a sum over the nonempty frequencies (empty
when $n=0$). For $v\in\mathbb R^I$ let $a(S)=\sum_i v_i\hat f_i(S)$ and
$Q=\sum_{i,j}v_iv_jC_{ij}$. Then $Q=\sum_{S\ne\emptyset}a(S)^2$. Moreover $Q=0$ holds if and
only if $a(S)=0$ for every nonempty $S$, and also if and only if the function
$x\mapsto\sum_i v_if_i(x)$ is constant on the cube.

Sources: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.16 (not read; unverified), for the covariance of two real
functions as a sum over nonempty frequencies, and Exercise 8.33(a), p. 240, for vector-valued
Fourier identities. The two equivalences for $Q=0$ are derived here. -/
theorem walsh_output_covariance_kernel {n : ℕ} {I : Type*} [Fintype I] (f : I → BoolCube n → ℝ)
    (v : I → ℝ) :
    let m := fun i => 𝔼 x, f i x
    let C := fun i j => (𝔼 x, f i x*f j x) - m i*m j
    let F := fun i => boolFourierCoeff n (f i)
    let T := (univ : Finset (Finset (Fin n))).erase ∅
    let a := fun S => ∑ i, v i*F i S
    let Q := ∑ i, ∑ j, v i*v j*C i j
    (∀ i j, C i j = ∑ S ∈ T, F i S*F j S) ∧ Q = ∑ S ∈ T, (a S)^2 ∧
      (Q = 0 ↔ ∀ S, S.Nonempty → a S = 0) ∧
      (Q = 0 ↔ ∃ c : ℝ, ∀ x, (∑ i, v i*f i x) = c) := by
  classical
  intro m C F T a Q
  have cov i j : C i j = ∑ S ∈ T, F i S * F j S := by
    have e := sum_erase_add (s := univ) (fun S => F i S * F j S) (mem_univ ∅)
    dsimp only [C,m,F,T] at *
    rw [expect_mul_eq_sum_boolFourierCoeff_mul, expect_eq_boolFourierCoeff_empty,
      expect_eq_boolFourierCoeff_empty]; linarith only [e]
  have quadratic : Q = ∑ S ∈ T, (a S)^2 := by
    dsimp only [Q]; simp_rw [cov,mul_sum]; rw [sum_comm];
    have row j : (∑ i,∑ S ∈ T,v i*v j*(F i S*F j S)) = ∑ S ∈ T,∑ i,v i*v j*(F i S*F j S) :=
      sum_comm ..
    simp_rw [row]; rw [sum_comm]; apply sum_congr rfl; intro S _
    dsimp only [a]; rw [sq,sum_mul_sum]
    apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _; ring
  have zero : Q = 0 ↔ ∀ S, S.Nonempty → a S = 0 := by
    rw [quadratic,sum_eq_zero_iff_of_nonneg fun S _ => sq_nonneg _]
    simp [T,nonempty_iff_ne_empty]
  let u := fun x => ∑ i,v i*f i x
  have coef S : boolFourierCoeff n u S = a S := by
    dsimp only [a,F,u]; simp_rw [boolFourierCoeff_eq_expect,sum_mul,expect_sum_comm,mul_assoc,
      ← mul_expect]
  refine ⟨cov,quadratic,zero,?_⟩; rw [zero]; constructor
  · intro all; refine ⟨a ∅, fun x => ?_⟩
    change u x = a ∅; rw [← sum_boolFourierCoeff_mul_cubeChi u x]
    simp_rw [coef]; rw [sum_eq_single ∅]
    · simp
    · intro S _ ne; simp [all S (nonempty_iff_ne_empty.mpr ne)]
    · simp
  · rintro ⟨c,h⟩ S hs
    have eq : u = fun _ => c := funext h
    rw [← coef,eq,boolFourierCoeff_const,ite_eq_right hs.ne_empty]

end BooleanCube
