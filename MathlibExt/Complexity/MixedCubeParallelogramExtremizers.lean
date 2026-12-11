/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Saturation of a four-table parallelogram average matches magnitudes and phases labelwise.**
With each table's fourth-power spectral sum normalized to one, their mixed four-point
average is at most one. It equals one precisely when all four absolute coefficients agree
at every frequency and the product of the four signed coefficients there is nonnegative.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.34(b), p. 168, asks for the Fourier formula for the
four-function order-two Gowers inner product. The sharp positive equality criterion for four
tables with unit fourth-power spectral sums, including labels on which coefficients vanish, is
proved here and is not asserted in that exercise. -/
theorem mixed_cube_parallelogram_extremizers {n : ℕ} (f g h k : BoolCube n → ℝ) :
    let c := boolFourierCoeff n
    let T := 𝔼 x, 𝔼 y, 𝔼 z,f x*g y*h z*k (cubeMul (cubeMul x y) z)
    T=(∑ S,c f S*c g S*c h S*c k S) ∧
      ((∑ S,c f S^4)=1 → (∑ S,c g S^4)=1 → (∑ S,c h S^4)=1 → (∑ S,c k S^4)=1 →
        T≤1 ∧ (T=1 ↔ ∀ S,|c f S|=|c g S| ∧ |c g S|=|c h S| ∧ |c h S|=|c k S| ∧
          0≤c f S*c g S*c h S*c k S)) := by
  classical
  intro c T
  have value : T=∑ S,c f S*c g S*c h S*c k S := by
    have fold : T=𝔼 x,𝔼 y,f x*g y*boolConv h k (cubeMul x y) := by
      simp only [T,boolConv,mul_expect,mul_assoc]
    rw [fold]; have tr x : (𝔼 y,f x*g y*boolConv h k (cubeMul x y))=
        𝔼 u,f x*g (cubeMul u x)*boolConv h k u := by
      have v := expect_comp_cubeMul (fun u => f x*g (cubeMul u x)*boolConv h k u) x
      simpa only [cubeMul_cubeMul_self,cubeMul_comm x] using v
    simp_rw [tr]; rw [expect_comm]; simp_rw [←expect_mul]
    change (𝔼 u,boolConv f g u*boolConv h k u)=_
    rw [expect_mul_eq_sum_boolFourierCoeff_mul]; simp_rw [boolFourierCoeff_boolConv]
    exact sum_congr rfl fun S _ => by dsimp [c]; ring
  let δ := fun (a b c d : ℝ) => (a^4+b^4+c^4+d^4)/4-a*b*c*d
  have id a b c d : 4*δ a b c d=(a^2-b^2)^2+(c^2-d^2)^2+2*(a*b-c*d)^2 := by dsimp [δ]; ring
  have pos a b c d : 0≤δ a b c d := by
    nlinarith only [id a b c d,sq_nonneg (a^2-b^2),sq_nonneg (c^2-d^2),sq_nonneg (a*b-c*d)]
  have sharp a b c d : δ a b c d=0 ↔ |a|=|b| ∧ |b|=|c| ∧ |c|=|d| ∧ 0≤a*b*c*d := by
    constructor
    · intro hit; have z := id a b c d; rw [hit,mul_zero] at z
      have p : a^2=b^2 := by
        nlinarith only [z,sq_nonneg (a^2-b^2),sq_nonneg (c^2-d^2),sq_nonneg (a*b-c*d)]
      have q : c^2=d^2 := by
        nlinarith only [z,sq_nonneg (a^2-b^2),sq_nonneg (c^2-d^2),sq_nonneg (a*b-c*d)]
      have r : a*b=c*d := by
        nlinarith only [z,sq_nonneg (a^2-b^2),sq_nonneg (c^2-d^2),sq_nonneg (a*b-c*d)]
      have s := congrArg (fun x : ℝ => |x|) r; simp only [abs_mul] at s
      have A := (sq_eq_sq_iff_abs_eq_abs _ _).mp p; have B := (sq_eq_sq_iff_abs_eq_abs _ _).mp q
      rw [A,B] at s; have mid : |b|=|d| := by nlinarith only [s,abs_nonneg b,abs_nonneg d]
      exact ⟨A,mid.trans B.symm,B,by rw [r,mul_assoc]; exact mul_self_nonneg _⟩
    · rintro ⟨p,q,r,sg⟩; have e := (abs_of_nonneg sg).symm; simp only [abs_mul,p,q,r] at e
      dsimp only [δ]; rw [e,←Even.pow_abs (by decide : Even 4) a,
        ←Even.pow_abs (by decide : Even 4) b,←Even.pow_abs (by decide : Even 4) c,
        ←Even.pow_abs (by decide : Even 4) d,p,q,r]; ring
  refine ⟨value,?_⟩; intro hf hg hh hk
  have eq : (∑ S,δ (c f S) (c g S) (c h S) (c k S))=1-T := by
    simp only [δ,sum_sub_distrib,←sum_div,sum_add_distrib,hf,hg,hh,hk,value]; ring
  have nonneg := sum_nonneg (s := univ) (fun S _ => pos (c f S) (c g S) (c h S) (c k S))
  refine ⟨by linarith only [nonneg,eq],?_⟩
  constructor
  · intro e; rw [e,sub_self,sum_eq_zero_iff_of_nonneg (fun S _ => pos ..)] at eq
    exact fun S => (sharp ..).mp (eq S (mem_univ _))
  · intro e; have z := sum_eq_zero (s := univ) (fun S _ => (sharp ..).mpr (e S))
    linarith only [eq,z]

end BooleanCube
