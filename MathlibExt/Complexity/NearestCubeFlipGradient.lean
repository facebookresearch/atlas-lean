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

/-- **Averaging edge coefficients fits the nearest integrable family of cube half-differences.**
For arbitrary real data $A_i(x)$, minimize the sum of the mean squared errors in the
half-differences $(g(x)-g(x^{\oplus i}))/2$. The unique centered fit has coefficient at
nonempty $S$ equal to the average of $\widehat{A_i}(S)$ over $i\in S$. Excess error is
the total influence of the difference of potentials, including for inconsistent data.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.37, p. 51, describes the Laplacian through flip
differences and Walsh degrees. The least-squares integration of an arbitrary family of proposed
half-differences, including inconsistent data, the unique centered potential and the exact
excess residual are proved here. -/
theorem nearest_cube_flip_gradient {n : ℕ} (A : Fin n → BoolCube n → ℝ) :
    let D := fun (f : BoolCube n → ℝ) i x => (f x-f (flipCoord x i))/2
    let L := fun f => ∑ i,𝔼 x,(D f i x-A i x)^2
    let b := fun S : Finset (Fin n) => (∑ i∈S,boolFourierCoeff n (A i) S)/S.card
    let g := fun x => ∑ S,b S*cubeChi n S x
    (𝔼 x,g x)=0 ∧ (∀ S,boolFourierCoeff n g S=b S) ∧
      (∀ f,L f=L g+boolTotalInfluence (fun x => f x-g x)) ∧
      ∀ f,(𝔼 x,f x)=0 → (L f=L g ↔ f=g) := by
  classical
  intro D L b g
  have cg S : boolFourierCoeff n g S=b S := boolFourierCoeff_sum_mul_cubeChi ..
  have mean : (𝔼 x,g x)=0 := by rw [expect_eq_boolFourierCoeff_empty,cg]; simp [b]
  have co f i S : boolFourierCoeff n (D f i) S=if i∈S then boolFourierCoeff n f S else 0 := by
    have e x : D f i x=(1/2:ℝ)*(f x-f (flipCoord x i)) := by dsimp [D]; ring
    rw [funext e,boolFourierCoeff_const_mul,boolFourierCoeff_sub,boolFourierCoeff_comp_flipCoord]
    split_ifs <;> ring
  have rows f : L f=
      ∑ S : Finset (Fin n),
        ∑ i,((if i∈S then boolFourierCoeff n f S else 0)-boolFourierCoeff n (A i) S)^2 := by
    dsimp only [L]; simp_rw [expect_sq_eq_sum_boolFourierCoeff_sq,boolFourierCoeff_sub,co]
    rw [sum_comm]
  have avg S : (∑ i∈S,(b S-boolFourierCoeff n (A i) S))=0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]; by_cases z : S.card=0
    · simp [card_eq_zero.mp z,b]
    · have nz : (S.card:ℝ)≠0 := by exact_mod_cast z
      dsimp only [b]; field_simp; ring
  have gap f : L f=L g+boolTotalInfluence (fun x => f x-g x) := by
    rw [rows,rows,boolTotalInfluence_eq_sum_card_mul_sq,←sum_add_distrib]
    apply sum_congr rfl; intro S _
    rw [cg,boolFourierCoeff_sub,cg]; let h := boolFourierCoeff n f S-b S
    have e i : ((if i∈S then boolFourierCoeff n f S else 0)-boolFourierCoeff n (A i) S)^2=
        ((if i∈S then b S else 0)-boolFourierCoeff n (A i) S)^2+
          (if i∈S then h^2 else 0)+2*h*(if i∈S then b S-boolFourierCoeff n (A i) S else 0) := by
      by_cases mem : i∈S <;> simp [mem,h]; ring
    simp_rw [e,sum_add_distrib,←mul_sum]; have v := avg S
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at v
    simp [h,v]
  refine ⟨mean,cg,gap,?_⟩; intro f mf; constructor
  · intro hit; have z : boolTotalInfluence (fun x => f x-g x)=0 := by linarith only [hit,gap f]
    rw [boolTotalInfluence_eq_sum_card_mul_sq,sum_eq_zero_iff_of_nonneg fun S _ =>
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)] at z
    apply boolFourierCoeff_injective; funext S; rcases S.eq_empty_or_nonempty with e|e
    · subst S; simp only [←expect_eq_boolFourierCoeff_empty,mf,mean]
    · have v := z S (mem_univ _); rw [boolFourierCoeff_sub] at v
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp v).resolve_left
      (by exact_mod_cast (card_pos.mpr e).ne')))
  · rintro rfl; rfl

end BooleanCube
