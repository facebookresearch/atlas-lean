/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset Matrix Real

/-- **Three orthonormal basis functions rebuild every point cell of the uniform ternary square.**
Use the constant one, the contrast $(\sqrt2,-\sqrt2/2,-\sqrt2/2)$ and the contrast
$(0,\sqrt6/2,-\sqrt6/2)$ on three equally likely symbols. Their uniform Gram matrix is the
identity, and the three coefficients reconstruct every one-symbol score. In two independent
copies, the coefficient of the point $(a,b)$ at $(i,j)$ is $\phi_i(a)\phi_j(b)/9$;
summing the resulting nine tensor terms recovers its indicator.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Examples 8.10 and 8.15, pp. 209 and 211, give the three-symbol uniform
basis and the expansion for the point (c,c); Exercises 8.4–8.5, p. 235, ask for verification.
The simultaneous point-kernel formulas for all nine input pairs, and reconstruction for
arbitrary single-symbol scores, are proved here. -/
theorem ternary_point_fourier_basis :
    let φ : Fin 3 → Fin 3 → ℝ := ![![1,1,1],![sqrt 2,-sqrt 2/2,-sqrt 2/2],![0,sqrt 6/2,-sqrt 6/2]]
    let C := fun (f : Fin 3 → ℝ) i => (∑ x,f x*φ i x)/3
    (∀ i j, (∑ x,φ i x*φ j x)/3=if i=j then 1 else 0) ∧
      (∀ f x, (∑ i,C f i*φ i x)=f x) ∧ ∀ a b : Fin 3,
        (∀ i j, (∑ x,∑ y,(if x=a ∧ y=b then (1:ℝ) else 0)*(φ i x*φ j y))/9=φ i a*φ j b/9) ∧
        ∀ x y, (∑ i,∑ j,(φ i a*φ j b/9)*(φ i x*φ j y))=if x=a ∧ y=b then 1 else 0 := by
  intro φ C
  have r2 := sq_sqrt (show 0 ≤ (2:ℝ) by norm_num); have r6 := sq_sqrt (show 0 ≤ (6:ℝ) by norm_num)
  have gram i j : (∑ x,φ i x*φ j x)/3=if i=j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [φ,Fin.sum_univ_succ] <;> nlinarith only [r2,r6]
  have kernel a x : (∑ i,φ i a*φ i x)=if x=a then 3 else 0 := by
    fin_cases a <;> fin_cases x <;> norm_num [φ,Fin.sum_univ_succ] <;> nlinarith only [r2,r6]
  refine ⟨gram,?_,?_⟩
  · intro f x; dsimp only [C]; simp_rw [div_mul_eq_mul_div,←sum_div,sum_mul,mul_assoc]
    rw [sum_comm]; simp_rw [←mul_sum,kernel]; simp [mul_ite]
  · intro a b; refine ⟨?_,?_⟩
    · intro i j; congr 1; simp_rw [ite_mul,one_mul,zero_mul]; simp [ite_and]
    · intro x y
      have e i j : φ i a*φ j b/9*(φ i x*φ j y)=(φ i a*φ i x)*(φ j b*φ j y)/9 := by ring
      simp_rw [e,←sum_div,←mul_sum,←sum_mul,kernel]
      by_cases hx : x=a <;> by_cases hy : y=b <;> norm_num [hx,hy]

end MathlibExt.Probability
