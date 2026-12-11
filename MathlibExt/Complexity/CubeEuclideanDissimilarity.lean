/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **Nonconstant Walsh signs characterize translation-invariant squared Euclidean distances.**
For a cube dissimilarity $d(xy)$ with $d(1)=0$, a finite real squared-distance realization
exists exactly when every nonconstant coefficient is nonpositive. For any realization the
coefficient at nonempty $S$ is $-2$ times the summed squared coordinate coefficients at
$S$. Character coordinates of amplitudes $\sqrt{-\widehat d(S)/2}$ suffice.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.53, pp. 65–66, asks about Euclidean distortion of the Hamming
metric. The exact isometric squared-distance criterion for arbitrary translation-invariant cube
dissimilarities vanishing at the identity, with explicit character coordinates, is proved here
rather than attributed to the exercise. -/
theorem cube_euclidean_dissimilarity {n : ℕ} (d : BoolCube n → ℝ) (zero : d (fun _ => true) = 0) :
    let c := boolFourierCoeff n d
    let fits := fun {I : Type} [Fintype I] (g : I → BoolCube n → ℝ) =>
      ∀ x y,d (cubeMul x y)=∑ i,(g i x-g i y)^2
    let F := fun S : Finset (Fin n) => fun x => if S=∅ then 0 else sqrt (-c S/2)*cubeChi n S x
    (∀ {I : Type} [Fintype I] (g : I → BoolCube n → ℝ),fits g →
      ∀ S,S≠∅ → c S= -2*∑ i,boolFourierCoeff n (g i) S^2) ∧
      ((∃ (k : ℕ) (g : Fin k → BoolCube n → ℝ),fits g) ↔ ∀ S,S≠∅ → c S≤0) ∧
      ((∀ S,S≠∅ → c S≤0) → fits F) := by
  classical
  intro c fits F
  let e : BoolCube n := fun _ => true
  have nec {I : Type} [Fintype I] (g : I → BoolCube n → ℝ) (fit : fits g) S (ns : S≠∅) :
      c S= -2*∑ i,boolFourierCoeff n (g i) S^2 := by
    have rep z : d z=∑ i,(2*(𝔼 x,(g i x)^2)-2*boolConv (g i) (g i) z) := by
      have h x : d z=∑ i,(g i x-g i (cubeMul x z))^2 := by
        have v := fit x (cubeMul z x)
        rw [cubeMul_comm x _,cubeMul_cubeMul_self,cubeMul_comm z x] at v; exact v
      calc d z = 𝔼 x : BoolCube n,d z := (Fintype.expect_const _).symm
           _ = _ := by
            have eq := expect_congr (s := univ) rfl (fun x _ => h x)
            rw [eq,expect_sum_comm]; apply sum_congr rfl; intro i _
            have v := expect_comp_cubeMul (fun x => (g i x)^2) z
            dsimp only [boolConv]; simp_rw [sub_sq,expect_add_distrib,expect_sub_distrib,mul_assoc,
              ←mul_expect,v,cubeMul_comm z]; ring
    have ce : (𝔼 x,cubeChi n S x)=0 := by
      rw [expect_eq_sum_div_two_pow,sum_cubeChi_eq_ite,ite_eq_right ns,zero_div]
    dsimp only [c]; rw [boolFourierCoeff_eq_expect]
    simp_rw [rep,sum_mul,expect_sum_comm,sub_mul,mul_assoc,expect_sub_distrib,←mul_expect,ce,
      mul_zero,zero_sub,←boolFourierCoeff_eq_expect,boolFourierCoeff_boolConv,sq]
    rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have suff (neg : ∀ S,S≠∅ → c S≤0) : fits F := by
    intro x y
    have origin : (∑ S,boolFourierCoeff n d S)=0 := by
      simpa [e,cubeChi,zero] using sum_boolFourierCoeff_mul_cubeChi d e
    have term S : (F S x-F S y)^2=c S*cubeChi n S (cubeMul x y)-c S := by
      by_cases nS : S=∅
      · simp [F,nS]
      · simp only [F,ite_eq_right nS,cubeChi_cubeMul]
        rw [←mul_sub,mul_pow,sq_sqrt (by linarith [neg S nS])]
        linear_combination (-c S/2)*(cubeChi_mul_self n S x)+(-c S/2)*(cubeChi_mul_self n S y)
    simp_rw [term,sum_sub_distrib]; dsimp only [c]
    rw [sum_boolFourierCoeff_mul_cubeChi,origin,sub_zero]
  refine ⟨nec,⟨?_,?_⟩,suff⟩
  · rintro ⟨k,g,h⟩ S ns; rw [nec g h S ns]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
  · intro neg; let iso := Fintype.equivFin (Finset (Fin n)); refine ⟨_,fun i => F (iso.symm i),?_⟩
    intro x y; rw [suff neg x y]; exact (iso.symm.sum_comp (fun S => (F S x-F S y)^2)).symm

end BooleanCube
