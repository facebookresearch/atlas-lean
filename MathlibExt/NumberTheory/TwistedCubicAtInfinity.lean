/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# The projective closure of the affine twisted cubic

## References

* A. Sutherland, *18.782 Introduction to Arithmetic Geometry*, Fall 2013, Lecture 13, Example 13.22.
-/

namespace MvPolynomial
open Polynomial

private lemma endPoint {K : Type*} [Field K] [IsAlgClosed K] (f : MvPolynomial (Fin 4) K)
    {d : ℕ} (hd : f.IsHomogeneous d) (hf : ∀ t : K, eval ![1,t,t^2,t^3] f = 0) :
    eval ![0,0,0,1] f = 0 := by
  let v : Fin 4 → K[X] := ![Polynomial.X^3,Polynomial.X^2,Polynomial.X,1]
  let q := eval₂Hom Polynomial.C v f
  have he (s : K) : q.eval s = eval ![s^3,s^2,s,1] f := by
    change Polynomial.evalRingHom s (eval₂Hom _ _ f) = _
    rw [map_eval₂Hom]; congr 1; ext i
    · simp
    · fin_cases i <;> simp [v]
  have hzero : Polynomial.X*q=0 := by
    apply Polynomial.funext; intro s
    rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_zero]
    by_cases hs : s=0
    · simp [hs]
    · have hv : ![s^3,s^2,s,1] = s^3 • (![1,s⁻¹,(s⁻¹)^2,(s⁻¹)^3] : Fin 4 → K) := by
        funext i; fin_cases i <;> dsimp <;> field_simp
      rw [he,hv,hd.eval_smul,hf,mul_zero,mul_zero]
  have hq := (mul_eq_zero.mp hzero).resolve_left Polynomial.X_ne_zero
  simpa [hq] using (he 0).symm

/-- **Homogenization and the extra line at infinity of the twisted cubic.**
Use homogeneous coordinates $[w:x:y:z]$ over an algebraically closed field. At $w=0$, the
two equations $x^2=wy$, $x^3=w^2z$ leave the whole line $x=0$, while the three quadrics
$x^2=wy$, $xy=wz$, $y^2=xz$ leave only $[0:0:0:1]$. On $w\ne0$ the three quadrics give
exactly $[1:t:t^2:t^3]$. Every homogeneous form vanishing on that parametrized affine curve
also vanishes at the remaining point at infinity, so it belongs to the projective closure.

Source: A. Sutherland, [*18.782 Introduction to Arithmetic Geometry*, Lecture 13](https://math.mit.edu/classes/18.782/2013fa/LectureNotes13.pdf), Fall 2013, Example 13.22, p. 6. -/
public theorem twisted_cubic_homogenization_at_infinity (K : Type*) [Field K] [IsAlgClosed K] :
    (∀ x y z : K, (x ^ 2 = 0*y ∧ x ^ 3 = (0:K)^2*z) ↔ x = 0) ∧
    (∀ x y z : K, (x ^ 2 = 0*y ∧ x*y = 0*z ∧ y ^ 2 = x*z) ↔ x = 0 ∧ y = 0) ∧
    (∀ w x y z : K, w ≠ 0 → ((x ^ 2 = w*y ∧ x*y = w*z ∧ y ^ 2 = x*z) ↔
      ∃ t : K, x = w*t ∧ y = w*t^2 ∧ z = w*t^3)) ∧
    ∀ (f : MvPolynomial (Fin 4) K) (d : ℕ), f.IsHomogeneous d →
      (∀ t : K, eval ![1,t,t^2,t^3] f = 0) → eval ![0,0,0,1] f = 0 := by
  refine ⟨?_,?_,?_,fun f _ hd hf => endPoint f hd hf⟩
  · intro x y z; simp
  · intro x y z; simp; aesop
  · intro w x y z hw; constructor
    · rintro ⟨h₁,h₂,-⟩
      refine ⟨x/w,by field_simp,?_,?_⟩
      · field_simp; linear_combination -h₁
      · field_simp; linear_combination -x*h₁-w*h₂
    · rintro ⟨t,rfl,rfl,rfl⟩; exact ⟨by ring,by ring,by ring⟩

end MvPolynomial
