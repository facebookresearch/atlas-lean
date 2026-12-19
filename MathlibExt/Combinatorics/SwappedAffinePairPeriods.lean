/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unordered affine output pairs at several input sums

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, affine field maps, Construction 3.23, p. 65. Vadhan constructs pairwise independent affine
maps. The erased orientation and the resulting intercept periods are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SwappedAffinePairPeriods

/-- **Folded seed weight of an unordered affine response.** The input keys sum
to $s$. Reversing their output assignment takes slope $a$ and intercept $b$ to slope
$-a$ and intercept $b+as$. At a constant map the formula counts its mass twice; this known
factor does not change identifiability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, affine field maps, Construction 3.23, p. 65. Vadhan uses affine seed maps on fields. The
untagged two-output observation is defined here. -/
def fold {F : Type*} [Field F] (w : F → F → ℝ) (s a b : F) := w a b+w (-a) (b+a*s)

/-- **A second input sum forces an intercept period in every difference row.**
Over any field, at two distinct input keys the unordered outputs have exactly the two affine
seeds described below, allowing coincidence. Two candidate weight tables agree at specified
input sums exactly when reflection negates their difference at the base sum and every
additional sum gives an intercept period. Zero slopes are consequently identified even
from the base sum. No uniform seed law or restriction to prime fields is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, affine field maps, Construction 3.23, p. 65. Vadhan proves pairwise independence for an
ordered pair of outputs. The reflected seed fibers and shift tests after erasing the order are
proved here. -/
theorem identify {F : Type*} [Field F] (u v : F → F → ℝ) (s : F) (S : Set F) :
    let d := fun a b ↦ u a b-v a b
    (∀ (x y a b c e : F),x ≠ y →
      (((c*x+e=a*x+b ∧ c*y+e=a*y+b) ∨ (c*x+e=a*y+b ∧ c*y+e=a*x+b)) ↔
        (c=a ∧ e=b) ∨ (c= -a ∧ e=b+a*(x+y)))) ∧
      ((fold u s=fold v s ∧ ∀ t∈S,fold u t=fold v t) ↔
        (∀ a b,d (-a) (b+a*s)= -d a b) ∧ ∀ t∈S,∀ a b,d a (b+a*(t-s))=d a b) ∧
      (fold u s=fold v s → ∀ b,u 0 b=v 0 b) := by
  intro d
  have test t : fold u t=fold v t ↔ ∀ a b,d (-a) (b+a*t)= -d a b := by
    constructor
    · intro eq a b; have h := congrFun (congrFun eq a) b; dsimp [fold] at h; dsimp [d]; linarith
    · intro eq; funext a b; have h := eq a b; dsimp [d] at h; dsimp [fold]; linarith
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro x y a b c e ne; constructor
    · rintro (⟨l,r⟩|⟨l,r⟩)
      · have z : (c-a)*(x-y)=0 := by linear_combination l-r
        have eq := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ne))
        subst c; exact Or.inl ⟨rfl,add_left_cancel l⟩
      · have z : (c+a)*(x-y)=0 := by linear_combination l-r
        have z' := (mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ne)
        have eq := eq_neg_of_add_eq_zero_left z'
        right; refine ⟨eq,?_⟩; rw [eq] at l; linear_combination l
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩); · left; simp
      right; constructor <;> ring
  · rintro ⟨base,other⟩; refine ⟨(test s).mp base,?_⟩; intro t ht a b
    have link := (test s).mp base a (b+a*(t-s))
    have target := (test t).mp (other t ht) a b
    rw [show b+a*(t-s)+a*s=b+a*t by ring] at link; linarith only [link,target]
  · rintro ⟨base,period⟩; refine ⟨(test s).mpr base,?_⟩; intro t ht; apply (test t).mpr; intro a b
    have h := base a (b+a*(t-s)); rw [period t ht,show b+a*(t-s)+a*s=b+a*t by ring] at h; exact h
  · intro e b; have h := (test s).mp e 0 b; simp [d] at h; linarith

end MathlibExt.Combinatorics.SwappedAffinePairPeriods
