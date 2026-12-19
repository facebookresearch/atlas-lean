/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Two integral matrices that become conjugate after adjoining the square root of two

## References

* Keith Conrad, *Ideal classes and matrix conjugation over ℤ*, Example 3.2.
-/

namespace Matrix

private abbrev pairA (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![3,10;1,3]
private abbrev pairB (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![3,5;2,3]

private lemma pattern (U : Matrix (Fin 2) (Fin 2) ℤ) : U*pairA ℤ=pairB ℤ*U ↔
    U=!![U 0 0,5*U 1 0;U 1 0,2*U 0 0] := by
  constructor
  · intro h
    have c := congrFun (congrFun h 0) 0; have d := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply,Fin.sum_univ_two,pairA,pairB] at c d
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> omega
  · intro h
    suffices ∀ a c : ℤ, !![a,5*c;c,2*a]*pairA ℤ=pairB ℤ*!![a,5*c;c,2*a] by
      exact h.symm ▸ this (U 0 0) (U 1 0)
    intro a c; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,pairA,pairB] <;> ring

/-- **The two square-root-ten matrices become conjugate over the square-root-two order.**
Let $A=\begin{pmatrix}3&10\\1&3\end{pmatrix}$ and $B=\begin{pmatrix}3&5\\2&3\end{pmatrix}$. An
integral $2\times2$ matrix $U$, not assumed invertible, satisfies $UA=BU$ if and only if
$U=\begin{pmatrix}a&5c\\c&2a\end{pmatrix}$ for some integers $a,c$, and then
$\det U=2a^2-5c^2$. No invertible integral matrix $U$ satisfies $UA=BU$. Over the quadratic order
$\mathbb Z[\sqrt2]$, the matrix $U=\begin{pmatrix}\sqrt2&5\\1&2\sqrt2\end{pmatrix}$ has
determinant $-1$, is invertible and satisfies $UA=BU$, so $A$ and $B$ become conjugate there.

Source: Keith Conrad, [*Ideal classes and matrix conjugation over ℤ*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/matrixconj.pdf), Example 3.2, pp. 7–8,
for the pair, its nonconjugacy over $\mathbb Z$ and the conjugating matrix over
$\mathbb Z[\sqrt2]$. The full classification of integral intertwiners, singular ones included,
is derived here. -/
public theorem sqrt_ten_matrix_pair_conjugate_after_sqrt_two :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![3,10;1,3]
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![3,5;2,3]
    (∀ U : Matrix (Fin 2) (Fin 2) ℤ, U*A=B*U ↔
      ∃ a c : ℤ, U=!![a,5*c;c,2*a] ∧ U.det=2*a^2-5*c^2) ∧
      (¬∃ U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ, (U:Matrix _ _ ℤ)*A=B*(U:Matrix _ _ ℤ)) ∧
      let t : ℤ√2 := ⟨0,1⟩; let U : Matrix (Fin 2) (Fin 2) (ℤ√2) := !![t,5;1,2*t]
      U.det= -1 ∧ IsUnit U ∧ U*A.map (Int.castRingHom (ℤ√2))=B.map (Int.castRingHom (ℤ√2))*U := by
  intro A B; have inter (U : Matrix (Fin 2) (Fin 2) ℤ) := pattern U
  constructor
  · intro U; constructor
    · intro h; have e := (inter U).mp h; refine ⟨_,_,e,?_⟩
      calc U.det = (!![U 0 0,5*U 1 0;U 1 0,2*U 0 0]).det := congrArg Matrix.det e
           _ = _ := by simp [Matrix.det_fin_two]; ring
    · rintro ⟨a,c,rfl,_⟩; apply (inter _).mpr; rfl
  constructor
  · rintro ⟨U,h⟩; have D := (Matrix.isUnit_iff_isUnit_det _).mp U.isUnit
    have pat := (inter U).mp h
    have d : U.val.det=2*(U.val 0 0)^2-5*(U.val 1 0)^2 := by
      nth_rw 1 [pat]; simp [Matrix.det_fin_two]; ring
    have impossible : ∀ a b : ZMod 5, 2*a^2-5*b^2≠1 ∧ 2*a^2-5*b^2≠ -1 := by decide
    rw [d] at D; obtain e|e := Int.isUnit_iff.mp D
    · exact (impossible (U.val 0 0) (U.val 1 0)).1 (by
        simpa using congrArg (Int.castRingHom (ZMod 5)) e)
    · change _= -1 at e
      exact (impossible (U.val 0 0) (U.val 1 0)).2 (by
        simpa using congrArg (Int.castRingHom (ZMod 5)) e)
  · intro t U; have rt : t*t=2 := by decide
    have det : U.det= -1 := by simp [U,det_fin_two]; linear_combination 2*rt
    refine ⟨det,(isUnit_iff_isUnit_det _).mpr (by rw [det]; exact isUnit_neg_one),?_⟩
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [U,A,B,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

end Matrix
