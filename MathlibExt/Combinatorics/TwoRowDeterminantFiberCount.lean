/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Singular evaluations of two affine row pencils

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, Algorithm 2.7, bipartite matching by determinant evaluation, pp. 15–16. Vadhan evaluates a
determinant with variables on graph edges. The exact two-row pencil fiber count is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.TwoRowDeterminantFiberCount
open Matrix Finset

/-- **Determinant after two independently weighted row replacements.** Replace two
distinct rows of a square matrix by affine functions of two scalar parameters. All other
entries remain fixed. The direction vectors can be supported on single edges or on masks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, Algorithm 2.7, bipartite matching by determinant evaluation, pp. 15–16. Vadhan uses edge
weights in a determinant test for bipartite matching. The two row perturbations are defined here.
-/
def pencil {I F : Type*} [Fintype I] [DecidableEq I] [Field F] (M : Matrix I I F) (i j : I)
    (u v w z : I → F) (x y : F) := ((M.updateRow i (u+x • v)).updateRow j (w+y • z)).det

/-- **A two-row pencil with nonzero mixed coefficient has two exact singularity counts.**
Over a finite field, let $a,b,c,d$ be the four determinants obtained by choosing the base
or direction vector separately at two distinct rows. Assume the direction-direction
determinant is nonzero. Each first parameter except one gives precisely one singular
second parameter. At the exceptional parameter all second parameters are singular if
$ad=bc$, and none otherwise. Thus the two exhaustive counts differ by the field size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1.1, Algorithm 2.7, bipartite matching by determinant evaluation, pp. 15–16. Vadhan tests a
determinant by numerical evaluation. The two-row slice polynomial and exact exceptional-fiber
count are proved here. -/
theorem count {I F : Type*} [Fintype I] [DecidableEq I] [Field F] [Fintype F] [DecidableEq F]
    (M : Matrix I I F) (i j : I) (ne : i ≠ j) (u v w z : I → F) :
    let det := fun r s ↦ ((M.updateRow i r).updateRow j s).det
    let a := det u w; let b := det v w; let c := det u z; let d := det v z
    let f := pencil M i j u v w z
    (∀ x y,f x y=a+b*x+c*y+d*x*y) ∧ (d≠0 →
      let N := Fintype.card F; let roots := fun x ↦ (univ.filter (fun y ↦ f x y=0)).card
      (∀ x,x≠ -c/d → roots x=1) ∧ roots (-c/d)=(if a*d=b*c then N else 0) ∧
        (∑ x,roots x)=N-1+(if a*d=b*c then N else 0)) := by
  classical
  intro det a b c d f
  have form x y : f x y=a+b*x+c*y+d*x*y := by
    have e (s : I → F) : det (u+x • v) s=det u s+x*det v s := by
      dsimp only [det]; simp_rw [updateRow_comm M ne]; rw [det_updateRow_add,det_updateRow_smul]
    change det (u+x • v) (w+y • z)=_
    calc _ = det (u+x • v) w+y*det (u+x • v) z := by
           dsimp only [det]; rw [det_updateRow_add,det_updateRow_smul]
         _ = _ := by rw [e,e]; dsimp only [a,b,c,d]; ring
  refine ⟨form,?_⟩; intro nz N roots
  have normal x (h : x≠ -c/d) : roots x=1 := by
    have k : c+d*x≠0 := by intro z; apply h; apply (eq_div_iff nz).mpr; linear_combination z
    let y := -(a+b*x)/(c+d*x)
    have one : univ.filter (fun t ↦ f x t=0)={y} := by
      ext t; simp only [mem_filter,mem_univ,true_and,mem_singleton]; rw [form,eq_div_iff k]
      constructor <;> intro e <;> linear_combination e
    dsimp only [roots]; rw [one,card_singleton]
  have exc : roots (-c/d)=if a*d=b*c then N else 0 := by
    have zero y : f (-c/d) y=0 ↔ a*d=b*c := by
      rw [form]; field_simp [nz]; constructor <;> intro e <;> linear_combination e
    dsimp only [roots]; simp_rw [zero]; by_cases eq : a*d=b*c <;> simp [eq,N]
  refine ⟨normal,exc,?_⟩; rw [← sum_erase_add _ _ (mem_univ (-c/d)),exc]
  rw [sum_congr (s₁ := univ.erase (-c/d)) rfl (fun x hx ↦ normal x (mem_erase.mp hx).1)]
  simp [N,card_erase_of_mem]

end MathlibExt.Combinatorics.TwoRowDeterminantFiberCount
