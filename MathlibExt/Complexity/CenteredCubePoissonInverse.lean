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

/-- **The cube Poisson equation has a unique centered solution for every centered forcing.**
Let $L$ sum the half-differences across the incident coordinate edges of the uniform cube.
The equation $Lv=f$ is solvable precisely when $f$ has mean zero. Omitting the constant
frequency and dividing every other coefficient by its degree gives a mean-zero table $u$
with $Lu=f-Ef$. In the solvable case every solution is $u$ plus a constant, including in
dimension zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.36 and Proposition 2.37, pp. 51–52, give the cube Laplacian
and its degree multiplier. The solvability criterion, explicit zero-mean inverse and uniqueness
modulo constants for its Poisson equation are proved here. -/
theorem centered_cube_poisson_inverse {n : ℕ} (f : BoolCube n → ℝ) :
    let L := fun (g : BoolCube n → ℝ) x => ∑ i, (g x-g (flipCoord x i))/2
    let c := boolFourierCoeff n f
    let m := 𝔼 x, f x
    let h := fun S : Finset (Fin n) => if S.Nonempty then c S/S.card else 0
    let u := fun x => ∑ S, h S*cubeChi n S x
    (𝔼 x, u x)=0 ∧ (∀ x, L u x = f x-m) ∧ ((∃ g, L g=f) ↔ m=0) ∧
      ∀ g, L g=f → ∃ b : ℝ, ∀ x, g x=u x+b := by
  classical
  intro L c m h u
  have symbol (g : BoolCube n → ℝ) S :
      boolFourierCoeff n (L g) S = S.card*boolFourierCoeff n g S := by
    have sumcoef (t : Fin n → BoolCube n → ℝ) : boolFourierCoeff n (fun x => ∑ i,t i x) S =
        ∑ i,boolFourierCoeff n (t i) S := by
      simp_rw [boolFourierCoeff_eq_expect,sum_mul,expect_sum_comm]
    dsimp only [L]; rw [sumcoef]; simp_rw [boolFourierCoeff_derivative]; simp [nsmul_eq_mul]
  have uc S : boolFourierCoeff n u S = h S := boolFourierCoeff_sum_mul_cubeChi _ _
  have fh x : L u x = f x-m := by
    apply congrFun (boolFourierCoeff_injective (a₁ := L u) (a₂ := fun x => f x-m) ?_) x
    funext S; rw [symbol,uc,boolFourierCoeff_sub,boolFourierCoeff_const]
    rcases S.eq_empty_or_nonempty with rfl|hs
    · simp [m,expect_eq_boolFourierCoeff_empty]
    · simp only [h,ite_eq_left hs,c,ite_eq_right hs.ne_empty,sub_zero]
      field_simp [Nat.cast_ne_zero.mpr hs.card_pos.ne']
  have mean : (𝔼 x,u x)=0 := by rw [expect_eq_boolFourierCoeff_empty,uc]; simp [h]
  refine ⟨mean,fh,?_,?_⟩
  · constructor
    · rintro ⟨g,eq⟩; have s := symbol g ∅; rw [eq] at s
      simpa [m,expect_eq_boolFourierCoeff_empty] using s
    · intro zero; exact ⟨u,funext fun x => by rw [fh,zero,sub_zero]⟩
  · intro g eq
    let d := fun x => g x-u x
    have van S (nz : S≠∅) : boolFourierCoeff n d S = 0 := by
      have hs := nonempty_iff_ne_empty.mpr nz
      have k : (S.card : ℝ)≠0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
      have e := symbol g S; rw [eq] at e; dsimp only [d]; rw [boolFourierCoeff_sub,uc,sub_eq_zero]
      dsimp only [h,c]; rw [ite_eq_left hs,eq_div_iff k]; simpa [mul_comm] using e.symm
    refine ⟨boolFourierCoeff n d ∅,fun x => ?_⟩
    have e := sum_boolFourierCoeff_mul_cubeChi d x
    rw [sum_eq_single ∅] at e
    · simpa [d] using (show g x = u x+boolFourierCoeff n d ∅ by simp [d] at e; linarith)
    · intro S _ nz; simp [van S nz]
    · simp

end BooleanCube
