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

/-- **Neighboring output masses determine the optimal estimate of a hidden input bit.**
Apply cube noise with $0<|r|<1$ to an arbitrary input law. If $m$ is the output mass and
$y$ the observation, the posterior mean of sign $i$ is
$y_i(1+r^2-(1-r^2)m(y^{(i)})/m(y))/(2r)$. For an estimate $a$ its squared risk is the
conditional variance $1-u^2$ plus $(a-u)^2$, where $u$ is that posterior mean.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.40, p. 53, gives the forward cube noise law. For a nonzero
signed interior correlation and an arbitrary input distribution, the posterior bit mean and
minimum conditional squared error in terms of two output masses are proved here. -/
theorem neighbor_noise_posterior {n : ℕ} (p : BoolCube n → ℝ) (nn : ∀ x, 0 ≤ p x)
    (mass : ∑ x, p x = 1) (r : ℝ) (nz : r ≠ 0) (hr : |r| < 1) (y : BoolCube n) (i : Fin n) :
    let K := fun x z : BoolCube n => ∏ j,(1+r*cubeVal (x j)*cubeVal (z j))/2
    let m := fun z => ∑ x,p x*K x z
    let q := fun x => p x*K x y / m y
    let u := cubeVal (y i)*(1+r^2-(1-r^2)*m (flipCoord y i)/m y)/(2*r)
    0 < m y ∧ (∑ x,q x)=1 ∧ (∑ x,q x*cubeVal (x i))=u ∧
      ∀ a : ℝ, (∑ x,q x*(a-cubeVal (x i))^2)=1-u^2+(a-u)^2 := by
  classical
  intro K m q u
  have kernel x z : 0 < K x z := by
    apply prod_pos; intro j _; have bounds := abs_lt.mp hr
    cases x j <;> cases z j <;> simp [cubeVal] <;> linarith [bounds.1,bounds.2]
  obtain ⟨x,hx⟩ : ∃ x,0 < p x := by
    by_contra! h; have all x := (h x).antisymm (nn x)
    simp_rw [all,sum_const_zero] at mass; norm_num at mass
  have pos : 0 < m y := (mul_pos hx (kernel x y)).trans_le
    (single_le_sum (fun z _ => mul_nonneg (nn z) (kernel z y).le) (mem_univ x))
  have one : (∑ x,q x)=1 := by dsimp only [q]; rw [←sum_div]; exact div_self pos.ne'
  have point z : (2*r)*(p z*K z y*cubeVal (z i))=cubeVal (y i)*
      ((1+r^2)*(p z*K z y)-(1-r^2)*(p z*K z (flipCoord y i))) := by
    dsimp only [K]; rw [←prod_erase_mul _ _ (mem_univ i),←prod_erase_mul _
      (fun j => (1+r*cubeVal (z j)*cubeVal (flipCoord y i j))/2) (mem_univ i)]
    have e j (h : j∈univ.erase i) : flipCoord y i j=y j := by simp [flipCoord,ne_of_mem_erase h]
    have same : (∏ j ∈ univ.erase i,(1+r*cubeVal (z j)*cubeVal (flipCoord y i j))/2)=
        ∏ j ∈ univ.erase i,(1+r*cubeVal (z j)*cubeVal (y j))/2 :=
      prod_congr rfl (fun j hj => by rw [e j hj])
    rw [same]; simp only [flipCoord_apply_self,cubeVal_not]
    cases z i <;> cases y i <;> simp [cubeVal] <;> ring
  have mu : (∑ x,q x*cubeVal (x i))=u := by
    dsimp only [q,u]; simp_rw [div_mul_eq_mul_div,←sum_div]; field_simp [pos.ne',nz]
    have h := congrArg (fun F : BoolCube n → ℝ => ∑ z,F z) (funext point)
    simp_rw [←mul_sum,sum_sub_distrib,←mul_sum] at h
    dsimp only [m] at *; linarith only [h]
  refine ⟨pos,one,mu,fun a => ?_⟩
  have each z : q z*(a-cubeVal (z i))^2=q z*a^2-(q z*cubeVal (z i))*(2*a)+q z := by
    cases z i <;> simp [cubeVal] <;> ring
  simp_rw [each,sum_add_distrib,sum_sub_distrib,←sum_mul,one,mu]; ring

end BooleanCube
