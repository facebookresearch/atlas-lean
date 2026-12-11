/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **The exact best separable fit across a bit depends on three section moments.**
For the two real sections $u,v$ of a cube table, write $A,B$ for their mean squares and $C$
for their mean product over the remaining bits. Approximate the sections by $ag,bg$, where
$a^2+b^2=1$. The smallest sum of the two squared mean errors is
$(A+B-\sqrt{(A-B)^2+4C^2})/2$. At each fixed direction the best common table is $au+bv$;
using another table costs exactly its squared distance from this one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.8, p. 236, asks for an orthogonal split associated with a
product coordinate. The best separable squared-error fit across a single fair bit and the other
bits, including the attained closed-form error and an explicit formula for the optimal remaining
factor, is proved here. -/
theorem cube_bit_separable_fit {n : ℕ} (u v : BoolCube n → ℝ) :
    let A := 𝔼 x,u x^2
    let B := 𝔼 x,v x^2
    let C := 𝔼 x,u x*v x
    let D := sqrt ((A-B)^2+4*C^2)
    let g := fun a b x => a*u x+b*v x
    let J := fun a b (f : BoolCube n → ℝ) => 𝔼 x,((u x-a*f x)^2+(v x-b*f x)^2)
    (∀ a b,a^2+b^2=1 → ∀ f,J a b f=J a b (g a b)+(𝔼 x,(f x-g a b x)^2)) ∧
      IsLeast {r : ℝ | ∃ (a b : ℝ) (f : BoolCube n → ℝ),a^2+b^2=1 ∧ J a b f=r}
        ((A+B-D)/2) := by
  classical
  intro A B C D g J
  let E := fun a b => A*a^2+2*C*a*b+B*b^2
  let L := (A+B+D)/2
  have dd : D^2=(A-B)^2+4*C^2 := sq_sqrt (by positivity)
  have mag : |A-B|≤D := by
    apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp; rw [sq_abs,dd]; linarith only [sq_nonneg C]
  have lA : A≤L := by dsimp [L]; linarith only [(abs_le.mp mag).2]
  have lB : B≤L := by dsimp [L]; linarith only [(abs_le.mp mag).1]
  have det : (L-A)*(L-B)=C^2 := by dsimp [L]; nlinarith only [dd]
  have defect a b (unit : a^2+b^2=1) : (L-A)*(L-E a b)=((L-A)*a-C*b)^2 := by
    dsimp only [E]; linear_combination -L*(L-A)*unit + b^2*det
  have bound a b (unit : a^2+b^2=1) : E a b≤L := by
    by_cases zero : L=A
    · have cz : C=0 := by rw [zero,sub_self,zero_mul] at det; nlinarith only [det]
      dsimp only [E]
      nlinarith only [mul_nonneg (sub_nonneg.mpr lB) (sq_nonneg b),
        congrArg (L*·) unit,zero,cz,congrArg (·*a^2) zero,
        congrArg (fun c => 2*c*a*b) cz]
    · have t := defect a b unit
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (t ▸ sq_nonneg _)
        (sub_pos.mpr (lt_of_le_of_ne lA (Ne.symm zero))))
  have att : ∃ a b : ℝ,a^2+b^2=1 ∧ E a b=L := by
    by_cases zero : L=A
    · exact ⟨1,0,by norm_num,by simp [E,zero]⟩
    · have t := sub_pos.mpr (lt_of_le_of_ne lA (Ne.symm zero))
      let r := sqrt (C^2+(L-A)^2)
      have p : 0<C^2+(L-A)^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos t)
      have rp : 0<r := sqrt_pos.mpr p
      have rr : r^2=C^2+(L-A)^2 := sq_sqrt p.le
      have un : (C/r)^2+((L-A)/r)^2=1 := by
        rw [div_pow,div_pow,←add_div,←rr,div_self (pow_ne_zero _ rp.ne')]
      have z := defect (C/r) ((L-A)/r) un
      rw [show (L-A)*(C/r)-C*((L-A)/r)=0 by ring,zero_pow (by decide : 2≠0)] at z
      exact ⟨_,_,un,(sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left t.ne')).symm⟩
  have risk a b (unit : a^2+b^2=1) f : J a b f=A+B-E a b+(𝔼 x,(f x-g a b x)^2) := by
    have pt x : (u x-a*f x)^2+(v x-b*f x)^2=u x^2+v x^2-
        (a^2*u x^2+2*a*b*(u x*v x)+b^2*v x^2)+(f x-g a b x)^2 := by
      dsimp only [g]; linear_combination (f x)^2*unit
    change (𝔼 x,((u x-a*f x)^2+(v x-b*f x)^2))=_
    have eq := expect_congr (s := univ) rfl (fun x _ => pt x)
    rw [eq]; simp only [expect_add_distrib,expect_sub_distrib,←mul_expect]
    dsimp only [A,B,C,E]; ring
  have minAt a b (unit : a^2+b^2=1) : J a b (g a b)=A+B-E a b := by simp [risk a b unit]
  refine ⟨fun a b un f => by rw [minAt a b un,risk a b un],⟨?_,?_⟩⟩
  · obtain ⟨a,b,un,fit⟩ := att; exact ⟨a,b,g a b,un,by rw [minAt a b un,fit]; dsimp [L]; ring⟩
  · rintro _ ⟨a,b,f,un,rfl⟩; rw [risk a b un f]; have max := bound a b un
    dsimp only [L] at max
    linarith only [max,expect_nonneg (s := univ) (fun x _ => sq_nonneg (f x-g a b x))]

end BooleanCube
