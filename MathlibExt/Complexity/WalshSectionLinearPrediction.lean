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

/-- **An observed cube section predicts each aliased amplitude by its share of total variance.**
Take a finite type $\Omega$ of outcomes with real weights $p$ (neither nonnegativity nor
normalization is assumed) and, for each outcome, Walsh amplitudes $Z_o(S,T)$ of a real table on
two blocks of bits. Assume $\sum_o p(o)Z_o(S,T)Z_o(U,V)=v(S,T)$ when $(S,T)=(U,V)$ and $0$
otherwise, with every $v(S,T)>0$. Observing the entire section with the second block fixed at
plus reveals one sum per first-block label. Among linear predictors from these sums, the unique
least-squares estimate of one amplitude, for this weighted sum, uses only its own sum, with
weight $v(S,T)$ over the sum of $v(S,\cdot)$. The irreducible error is $v(S,T)$ times one minus
that weight; arbitrary competing weights incur an explicit sum of squared deviations.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Corollary 3.22, p. 77, describes coefficients under random restrictions.
The optimal linear prediction of parity amplitudes from one full observed section and its
irreducible error, for such weighted sums, are proved here. -/
theorem walsh_section_linear_prediction {n m : ℕ} {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (Z : Ω → Finset (Fin n) → Finset (Fin m) → ℝ)
    (v : Finset (Fin n) → Finset (Fin m) → ℝ) (pv : ∀ S T, 0 < v S T)
    (mom : ∀ S T U V, (∑ o, p o * Z o S T * Z o U V) = if S = U ∧ T = V then v S T else 0) :
    let sectionScore := fun o (x : BoolCube n) (y : BoolCube m) =>
      ∑ S,∑ T,Z o S T*cubeChi n S x*cubeChi m T y
    let Y := fun o S => boolFourierCoeff n (fun x => sectionScore o x (fun _ => true)) S
    let D := fun S => ∑ T,v S T
    let w := fun S T U => if U=S then v S T/D S else 0
    let loss := fun S T (b : Finset (Fin n) → ℝ) => ∑ o,p o*(Z o S T-∑ U,b U*Y o U)^2
    (∀ o S,Y o S=∑ T,Z o S T) ∧ ∀ S T,
      loss S T (w S T)=v S T*(1-v S T/D S) ∧ ∀ b,
        loss S T b=loss S T (w S T)+∑ U,D U*(b U-w S T U)^2 ∧
          (loss S T b=loss S T (w S T) ↔ b=w S T) := by
  classical
  intro sectionScore Y D w loss
  have obs o S : Y o S=∑ T,Z o S T := by
    have shape x : sectionScore o x (fun _ => true)=∑ U,(∑ V,Z o U V)*cubeChi n U x := by
      dsimp only [sectionScore]; simp [cubeChi,Finset.sum_mul]
    dsimp only [Y]; simp_rw [shape]; exact boolFourierCoeff_sum_mul_cubeChi ..
  have pos S : 0<D S := sum_pos (fun T _ => pv S T) univ_nonempty
  have mixed S T U : (∑ o,p o*Z o S T*Y o U)=if U=S then v S T else 0 := by
    simp_rw [obs,mul_sum]; rw [sum_comm]; simp_rw [mom]; by_cases eq : U=S
    · subst U; simp
    · simp [Ne.symm eq,eq]
  have yy S U : (∑ o,p o*Y o S*Y o U)=if S=U then D S else 0 := by
    have each o : p o*Y o S*Y o U=∑ T,p o*Z o S T*Y o U := by rw [obs o S,mul_sum,sum_mul]
    simp_rw [each]; rw [sum_comm]; simp_rw [mixed]; by_cases eq : S=U <;> simp [eq,eq_comm,D]
  let est := fun (b : Finset (Fin n) → ℝ) o => ∑ U,b U*Y o U
  have cross S T b : (∑ o,p o*Z o S T*est b o)=b S*v S T := by
    dsimp only [est]; simp_rw [mul_sum,mul_left_comm (p _*Z _ _ _ )]
    rw [sum_comm]; simp_rw [←mul_sum,mixed]; simp [mul_ite]
  have square b : (∑ o,p o*(est b o)^2)=∑ U,D U*(b U)^2 := by
    dsimp only [est]; simp_rw [sq,sum_mul_sum,mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro U _; rw [sum_comm]
    have term V o : p o*(b U*Y o U*(b V*Y o V))=b U*b V*(p o*Y o U*Y o V) := by ring
    simp_rw [term,←mul_sum,yy]; simp [mul_ite, mul_comm]
  have form S T b : loss S T b=v S T-2*b S*v S T+∑ U,D U*(b U)^2 := by
    have term o : p o*(Z o S T-est b o)^2=
        p o*Z o S T*Z o S T-2*(p o*Z o S T*est b o)+p o*(est b o)^2 := by ring
    change (∑ o,p o*(Z o S T-est b o)^2)=_
    simp_rw [term,sum_add_distrib,sum_sub_distrib,←mul_sum,cross,square,mom]; simp; ring
  have price S T (b : Finset (Fin n) → ℝ) : (∑ U,D U*(b U-w S T U)^2)=
      (∑ U,D U*(b U)^2)-2*b S*v S T+(v S T)^2/D S := by
    have step U : D U*(b U-w S T U)^2=D U*(b U)^2+
        (if U=S then -2*b S*v S T+(v S T)^2/D S else 0) := by
      by_cases eq : U=S
      · subst U; simp only [w,ite_true]; field_simp [(pos S).ne']; ring
      · simp [w,eq]
    simp_rw [step,sum_add_distrib]; simp; ring
  refine ⟨obs,?_⟩; intro S T
  have best : loss S T (w S T)=v S T*(1-v S T/D S) := by
    rw [form]; dsimp only [w]
    simp only [ite_true,ite_pow,zero_pow (by decide : 2≠0),mul_ite,mul_zero,sum_ite_eq',mem_univ]
    field_simp [(pos S).ne']; ring
  refine ⟨best,?_⟩; intro b
  have gap : loss S T b=loss S T (w S T)+∑ U,D U*(b U-w S T U)^2 := by
    rw [best,form,price]; ring
  refine ⟨gap,⟨?_,fun e => e ▸ rfl⟩⟩; intro e
  have tot : (∑ U,D U*(b U-w S T U)^2)=0 := by linarith only [gap,e]
  funext U; have each := (sum_eq_zero_iff_of_nonneg (fun U _ => mul_nonneg (pos U).le
      (sq_nonneg (b U-w S T U)))).mp tot U (mem_univ _)
  have z := (mul_eq_zero.mp each).resolve_left (pos U).ne'; nlinarith only [z]

end BooleanCube
