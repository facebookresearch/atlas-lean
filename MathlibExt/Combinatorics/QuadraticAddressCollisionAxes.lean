/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Collision-only observations of quadratic address tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, polynomial hash families, pp. 72–73; §3.5.3, address collisions, pp. 66–67. Vadhan
discusses polynomial families and address collisions. The axis classification and the
triple-collision calibration are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.QuadraticAddressCollisionAxes
open Finset

/-- **Pair-conflict readings indexed by the key sum.** Constant maps collide on
every pair, nonconstant linear maps on none. For a quadratic polynomial with nonzero leading
coefficient, two distinct inputs collide just when their sum is the prescribed axis.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, polynomial hash families, pp. 72–73; §3.5.3, address collisions, pp. 66–67. Vadhan
considers polynomial hash maps and collisions. The collision-axis readout is defined here. -/
def readout {F : Type*} (c : ℝ) (a : F → ℝ) (s : F) := c+a s

/-- **One triple-conflict reading separates constant hashes from quadratic axes.**
Over a finite field in which two is nonzero, every axis occurs as the sum of distinct keys.
A simultaneous collision of three distinct keys holds only for a constant quadratic-or-lower
hash. With the aggregate masses normalized, the full pair readings leave one scalar ambiguity:
constant mass can rise only by lowering every axis mass equally. A triple reading fixes this
scalar and the remaining linear mass. Nonnegativity yields the exact admissible constraints.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, polynomial hash families, pp. 72–73; §3.5.3, address collisions, pp. 66–67. Vadhan uses
polynomial hash families over fields. The collision-only classification and its mass-transfer
interval are proved here. -/
theorem classify {F : Type*} [Field F] [Fintype F] (odd : (2 : F) ≠ 0) (c l : ℝ) (a : F → ℝ)
    (norm : c + l + (∑ s, a s) = 1) :
    let f := fun A B C x : F ↦ A*x^2+B*x+C
    (∀ A B C x y,x≠y → (f A B C x=f A B C y ↔ A*(x+y)+B=0)) ∧
      (∀ A B C x y z,x≠y → x≠z → y≠z →
        ((f A B C x=f A B C y ∧ f A B C x=f A B C z) ↔ A=0 ∧ B=0)) ∧
      (∀ s : F,∃ x y,x≠y ∧ x+y=s) ∧
      (∀ C L (b : F → ℝ),C+L+(∑ s,b s)=1 →
        ((∀ s,readout c a s=readout C b s) ↔ ∃ t,C=c+t ∧ (∀ s,b s=a s-t) ∧
          L=l+((Fintype.card F:ℝ)-1)*t)) ∧
      (∀ t : ℝ,(0 ≤ c+t ∧ (∀ s,0 ≤ a s-t) ∧ 0 ≤ l+((Fintype.card F:ℝ)-1)*t) ↔
        -c ≤ t ∧ (∀ s,t ≤ a s) ∧ -l ≤ ((Fintype.card F:ℝ)-1)*t) := by
  intro f
  have pair A B C x y (ne : x≠y) : f A B C x=f A B C y ↔ A*(x+y)+B=0 := by
    have factor : f A B C x-f A B C y=(x-y)*(A*(x+y)+B) := by dsimp [f]; ring
    rw [← sub_eq_zero,factor,mul_eq_zero]; simp [sub_ne_zero.mpr ne]
  refine ⟨pair,?_,?_,?_,?_⟩
  · intro A B C x y z xy xz yz; rw [pair _ _ _ _ _ xy,pair _ _ _ _ _ xz]; constructor
    · rintro ⟨u,v⟩; have eq : A*(y-z)=0 := by linear_combination u-v
      have aa := (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr yz)
      simpa [aa] using And.intro aa u
    · rintro ⟨rfl,rfl⟩; simp
  · intro s; by_cases zero : s=0
    · refine ⟨1,-1,?_,by simp [zero]⟩; intro e; apply odd; linear_combination e
    · exact ⟨0,s,Ne.symm zero,zero_add s⟩
  · intro C L b total; constructor
    · intro same; let t := C-c
      have row s : b s=a s-t := by have h := same s; dsimp [readout,t] at *; linarith
      refine ⟨t,by dsimp [t]; ring,row,?_⟩
      simp_rw [row,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at total
      dsimp [t] at *; linarith only [total,norm]
    · rintro ⟨t,rfl,row,_⟩ s; dsimp [readout]; rw [row]; ring
  · intro t; constructor <;> rintro ⟨h,k,l'⟩ <;>
      exact ⟨by linarith,fun s ↦ by linarith only [k s],by linarith⟩

/-- **Pair-only data on three field elements can hide the entire quadratic component.**
One model puts a quarter on each quadratic axis and none on constants. Another assigns a
quarter to constants and none to any quadratic axis. Their normalized pair readings agree;
the remaining weight goes to injective linear maps in each model.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, polynomial hash families, pp. 72–73; §3.5.3, address collisions, pp. 66–67. Vadhan uses
finite fields for hashing. These two collision profiles are constructed here. -/
theorem ambiguity :
    let a := fun _ : ZMod 3 ↦ (1/4:ℝ); let b := fun _ : ZMod 3 ↦ (0:ℝ)
    (1/4:ℝ)+(∑ s,a s)=1 ∧ (1/4:ℝ)+3/4+(∑ s,b s)=1 ∧
      (∀ s,readout 0 a s=readout (1/4) b s) ∧ (0:ℝ)≠1/4 := by
  norm_num [readout,ZMod.card]

end MathlibExt.Combinatorics.QuadraticAddressCollisionAxes
