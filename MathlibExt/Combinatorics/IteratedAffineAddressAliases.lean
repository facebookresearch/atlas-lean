/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

/-!
# Repeated application of one affine address seed

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, pp. 64–65. Vadhan samples affine maps of a field. The repeated-map
observation and its coefficient fibers are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.IteratedAffineAddressAliases
variable {F : Type*} [Field F]

/-- **Address reached by repeated updates with one affine seed.** The same slope
and offset are reused at each iteration; the zeroth address equals the initial key.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, pp. 64–65. Vadhan constructs affine field hash families. Reusing one
affine update is defined here. -/
def addr (a b : F) (x : F) : ℕ → F
  | 0 => x
  | n+1 => a*addr a b x n+b

/-- **Two more addresses remove every square-iterate ambiguity.** On a field observe
the two-step address at two distinct keys. The slope of this observed affine map must be
the square of the hidden slope; its offset is the hidden offset times one plus that slope.
A slope of minus one hides all offsets. With the three-step addresses at the same two keys,
both seed coefficients are unique, including for a constant update and in characteristic two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23, pp. 64–65. Vadhan identifies an affine function from two named values.
The square-iterate fibers and the extra horizon that resolves them are proved here. -/
theorem identify (x y : F) (distinct : x ≠ y) (a b : F) :
    let slope := (addr a b y 2-addr a b x 2)/(y-x)
    let shift := addr a b x 2-slope*x
    (∀ c d,((addr c d x 2=addr a b x 2 ∧ addr c d y 2=addr a b y 2) ↔
      c^2=slope ∧ (1+c)*d=shift)) ∧
      (∀ d e x : F,addr (-1) d x 2=addr (-1) e x 2) ∧
      (∀ c d,(∀ k,k=2 ∨ k=3 → addr c d x k=addr a b x k ∧ addr c d y k=addr a b y k) →
        c=a ∧ d=b) := by
  intro slope shift
  have sq (a b x : F) : addr a b x 2=a^2*x+(1+a)*b := by dsimp [addr]; ring
  have sl : slope=a^2 := by
    dsimp [slope]; rw [sq,sq]; apply (div_eq_iff (sub_ne_zero.mpr distinct.symm)).mpr; ring
  have sh : shift=(1+a)*b := by dsimp [shift]; rw [sl,sq]; ring
  have fibers c d : (addr c d x 2=addr a b x 2 ∧ addr c d y 2=addr a b y 2) ↔
      c^2=slope ∧ (1+c)*d=shift := by
    rw [sl,sh]; simp only [sq]; constructor
    · rintro ⟨p,q⟩; have s : c^2=a^2 := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr distinct); linear_combination p-q
      exact ⟨s,by rw [s] at p; linear_combination p⟩
    · rintro ⟨s,h⟩; rw [s,h]; exact ⟨rfl,rfl⟩
  refine ⟨fibers,fun d e z ↦ by simp [sq],?_⟩
  intro c d obs; have h := obs 2 (Or.inl rfl); have cube := obs 3 (Or.inr rfl)
  obtain ⟨s,off⟩ := (fibers c d).mp h; rw [sl] at s; rw [sh] at off
  have H := cube.1; have K := cube.2
  change c*addr c d x 2+d=a*addr a b x 2+b at H
  change c*addr c d y 2+d=a*addr a b y 2+b at K
  rw [h.1] at H; rw [h.2] at K
  by_cases az : a=0
  · rw [az] at s; have cz : c=0 := by simpa using s
    rw [cz,az] at off; exact ⟨cz.trans az.symm,by simpa using off⟩
  · have sep : addr a b x 2≠addr a b y 2 := by
      rw [sq,sq]; exact fun e ↦ distinct (mul_left_cancel₀ (pow_ne_zero 2 az) (add_right_cancel e))
    have ca : c=a := by apply mul_right_cancel₀ (sub_ne_zero.mpr sep); linear_combination H-K
    rw [ca] at H; exact ⟨ca,add_left_cancel H⟩

end MathlibExt.Combinatorics.IteratedAffineAddressAliases
