/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Matrix
open scoped BigOperators

/-- **Independent cube samples give a factorial second determinant moment for Walsh evaluation.**
Evaluate $k$ distinct Walsh labels on $k$ independent uniform samples. The squared
interpolation determinant has mean $k!$. Pairing the determinant with the one formed from
arbitrary replacement columns gives $k!$ times the determinant of their coefficient
matrix on those same labels, so squared volume gives a normalized sampling density.

Source: C. Andréief, *Note sur une relation entre les intégrales définies des produits des
fonctions*, Mémoires de la Société des sciences physiques et naturelles de Bordeaux (1886) (not
read; unverified); stated in P. J. Forrester,
[*Meet Andréief, Bordeaux 1886, and Andreev, Kharkov 1882–83*](https://arxiv.org/abs/1806.10411),
eq. (1.7), with its discrete form in §2.3. The identity with replacement columns is that discrete
form for the uniform distribution on the cube, with Fourier coefficients as in R. O'Donnell,
[*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition,
Proposition 1.8. The other two follow from it and the orthonormality of the characters (ibid.,
Theorem 1.5). The book's Exercise 1.12, pp. 36–37, describes the Walsh–Hadamard matrix, and Exercise
3.41(a), p. 90, asks about estimating coefficients from shared samples. -/
theorem random_walsh_interpolation_volume {n k : ℕ} (A : Fin k → Finset (Fin n))
    (inj : Function.Injective A) :
    let W : (Fin k → BoolCube n) → Matrix (Fin k) (Fin k) ℝ :=
      fun x i j => cubeChi n (A j) (x i)
    let H : (Fin k → BoolCube n → ℝ) → (Fin k → BoolCube n) → Matrix (Fin k) (Fin k) ℝ :=
      fun g x i j => g j (x i)
    let C : (Fin k → BoolCube n → ℝ) → Matrix (Fin k) (Fin k) ℝ :=
      fun g i j => boolFourierCoeff n (g j) (A i)
    (∀ g,(𝔼 x,(W x).det*(H g x).det)=(k.factorial:ℝ)*(C g).det) ∧
      (𝔼 x,(W x).det^2)=(k.factorial:ℝ) ∧ (𝔼 x,(W x).det^2/k.factorial)=1 := by
  classical
  intro W H C
  let sign := fun σ : Equiv.Perm (Fin k) => ((Equiv.Perm.sign σ : ℤˣ) : ℤ) |> Int.cast (R := ℝ)
  have first g : (𝔼 x,(W x).det*(H g x).det)=(k.factorial:ℝ)*(C g).det := by
    have expand (σ : Equiv.Perm (Fin k)) :
        (𝔼 x : Fin k → BoolCube n, (∏ i,cubeChi n (A (σ i)) (x i))*(H g x).det)=
          sign σ*(C g).det := by
      have norm (h : Fin k → BoolCube n → ℝ) :
          (𝔼 x : Fin k → BoolCube n,∏ i,h i (x i))=∏ i,𝔼 y,h i y := by
        simp_rw [Fintype.expect_eq_sum_div_card,prod_div_distrib,Fintype.prod_sum]; simp
      have v x : (H g x).det=∑ τ : Equiv.Perm (Fin k),sign τ*∏ i,g (τ i) (x i) := by
        rw [←det_transpose,det_apply']; rfl
      simp_rw [v,mul_sum,expect_sum_comm]; have term (τ : Equiv.Perm (Fin k)) :
          (𝔼 x : Fin k → BoolCube n,(∏ i,cubeChi n (A (σ i)) (x i))*(sign τ*∏ i,g (τ i) (x i)))=
          sign τ*∏ i,(C g) (σ i) (τ i) := by
        have e (x : Fin k → BoolCube n) :
            (∏ i,cubeChi n (A (σ i)) (x i))*(sign τ*∏ i,g (τ i) (x i))=
            sign τ*∏ i,(g (τ i) (x i)*cubeChi n (A (σ i)) (x i)) := by rw [prod_mul_distrib]; ring
        simp_rw [e,←mul_expect]; congr 1
        rw [norm (fun i y => g (τ i) y*cubeChi n (A (σ i)) y)]
        exact prod_congr rfl fun i _ => (boolFourierCoeff_eq_expect ..).symm
      simp_rw [term]; let M := (C g).submatrix σ id
      have changeRows : M.det=sign σ*(C g).det := det_permute ..
      rw [←changeRows,←det_transpose,det_apply']; rfl
    have v x : (W x).det=∑ σ : Equiv.Perm (Fin k),sign σ*∏ i,cubeChi n (A (σ i)) (x i) := by
      rw [←det_transpose,det_apply']; rfl
    simp_rw [v,sum_mul,expect_sum_comm,mul_assoc,←mul_expect,expand,←mul_assoc]
    have sq σ : sign σ*sign σ=1 := by
      dsimp [sign]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    simp_rw [sq,one_mul]; simp [nsmul_eq_mul,Fintype.card_perm]
  have ortho : C (fun j => cubeChi n (A j))=1 := by
    ext i j; dsimp [C]; rw [boolFourierCoeff_cubeChi,Matrix.one_apply]
    by_cases eq : i=j <;> simp [eq,inj.eq_iff,eq_comm]
  have second := first (fun j => cubeChi n (A j)); rw [ortho,det_one,mul_one] at second
  change (𝔼 x,(W x).det*(W x).det)=(k.factorial:ℝ) at second
  refine ⟨first,by simpa [sq] using second,?_⟩
  rw [←expect_div]; simp_rw [sq,second]; exact div_self (by positivity)

end BooleanCube
