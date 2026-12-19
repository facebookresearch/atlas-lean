/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Couplings that orient an anonymous persistent walk mode

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk operators, pp. 36–37. Vadhan uses powers of transition operators to study walks. The
unknown persistent choice and its orientation through the third lag are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.PersistentModeCubicBridgeSigns
open Matrix

/-- **Doubled pooled endpoint operator when one fair hidden mode persists.** In a
finite common coordinate system the two one-step operators are $A+D$ and $A-D$. A
mode is chosen just once, not independently at each tick. Doubling the recorded
average removes a constant factor; these matrices can be expressed in a basis
other than the vertex basis of a walk.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk operators, pp. 36–37. Vadhan evolves a walk by taking powers of a transition matrix.
This persistent anonymous choice and its pooled operators are defined here. -/
def pooled {I : Type*} [Fintype I] [DecidableEq I] (A D : Matrix I I ℝ) (n : ℕ) :=
  (A+D)^n+(A-D)^n

private theorem two {I : Type*} [Fintype I] [DecidableEq I] (A D : Matrix I I ℝ) :
    pooled A D 2 = A^2+A^2+(D^2+D^2) := by dsimp [pooled]; noncomm_ring

private theorem three {I : Type*} [Fintype I] [DecidableEq I] (A D : Matrix I I ℝ) :
    pooled A D 3 = (A^3+A*D^2+D^2*A)+(A^3+A*D^2+D^2*A)+(D*A*D+D*A*D) := by
  dsimp [pooled]; noncomm_ring

/-- **Cubic lags synchronize the signs left undetermined by squared lags.** The
mean one-step operator on a finite state set is known. In supplied coordinates the
reference difference
is diagonal with nonzero entries of pairwise different magnitude. An arbitrary
rival fitting lags two and three must be diagonal, with each entry either kept
or reversed. Its sign choices must agree across every nonzero coupling of $A$;
conversely these restrictions suffice. Thus disconnected components really can
be reversed separately even when the competitor is not assumed symmetric.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk operators, pp. 36–37. Vadhan studies powers of walk operators. This sign
classification uses pooling over a fixed hidden mode, not comparison of ordinary matrix square
roots. -/
theorem fiber {I : Type*} [Fintype I] [DecidableEq I] (A U : Matrix I I ℝ) (d : I → ℝ)
    (nz : ∀ i, d i ≠ 0) (distinct : Function.Injective (fun i ↦ (d i) ^ 2)) :
    (pooled A U 2=pooled A (diagonal d) 2 ∧ pooled A U 3=pooled A (diagonal d) 3) ↔
      ∃ z : I → ℝ,U=diagonal (fun i ↦ z i*d i) ∧ (∀ i,z i=1 ∨ z i= -1) ∧
        ∀ i j,A i j≠0 → z i=z j := by
  classical
  let D := diagonal d
  have DD : D^2=diagonal (fun i ↦ (d i)^2) := by simp [D,pow_two,diagonal_mul_diagonal]
  have cancel (P B C : Matrix I I ℝ) (h : P+(B+B)=P+(C+C)) : B=C := by
    have e := add_left_cancel h; ext i j; have q := congrFun (congrFun e i) j
    change B i j+B i j=C i j+C i j at q; linarith only [q]
  constructor
  · rintro ⟨s,c⟩; rw [two,two] at s; have square : U^2=D^2 := cancel _ _ _ s
    rw [three,three] at c; change _=(_+_)+(D*A*D+D*A*D) at c
    rw [square] at c; have bridge : U*A*U=D*A*D := cancel _ _ _ c
    have comm : U*diagonal (fun i ↦ (d i)^2)=diagonal (fun i ↦ (d i)^2)*U := by
      rw [←DD,←square]; noncomm_ring
    have diag : U=diagonal (fun i ↦ U i i) := by
      ext i j; by_cases eq : i=j
      · subst j; simp
      · have e := congrFun (congrFun comm i) j; simp only [mul_diagonal,diagonal_mul] at e
        rw [diagonal_apply_ne _ eq]
        apply (mul_eq_zero.mp
          (show U i j*((d j)^2-(d i)^2)=0 by linear_combination e)).resolve_right
        exact sub_ne_zero.mpr (distinct.ne (Ne.symm eq))
    let z := fun i ↦ U i i/d i
    have zd i : z i*d i=U i i := div_mul_cancel₀ _ (nz i)
    have sign i : z i=1 ∨ z i= -1 := by
      have e := congrFun (congrFun (square.trans DD) i) i
      conv_lhs at e => rw [diag,pow_two,diagonal_mul_diagonal]
      simp only [diagonal_apply_eq] at e
      have t : (z i-1)*(z i+1)=0 := by
        apply mul_right_cancel₀ (pow_ne_zero 2 (nz i))
        rw [zero_mul]; rw [←zd] at e; linear_combination e
      rcases mul_eq_zero.mp t with l|l <;> grind
    refine ⟨z,by simpa only [zd] using diag,sign,?_⟩; intro i j live
    have e := congrFun (congrFun bridge i) j; conv_lhs at e => rw [diag]
    simp only [D,mul_diagonal,diagonal_mul,←zd] at e
    have prod : z i*z j=1 := by
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (nz i) live) (nz j)); linear_combination e
    rcases sign i with l|l <;> rcases sign j with h|h <;> grind
  · rintro ⟨z,rfl,h,edge⟩; let E := diagonal (fun i ↦ z i*d i)
    have square : E^2=D^2 := by
      rw [DD]; simp only [E,pow_two,diagonal_mul_diagonal]
      congr 1; funext i; rcases h i with t|t <;> rw [t] <;> ring
    have bridge : E*A*E=D*A*D := by
      ext i j; simp only [E,D,mul_diagonal,diagonal_mul]
      by_cases eq : A i j=0
      · rw [eq]; ring
      · rw [edge i j eq]; rcases h j with t|t <;> rw [t] <;> ring
    change pooled A E 2=pooled A D 2 ∧ pooled A E 3=pooled A D 3
    simp only [two,three,square,bridge,and_self]

end MathlibExt.Probability.PersistentModeCubicBridgeSigns
