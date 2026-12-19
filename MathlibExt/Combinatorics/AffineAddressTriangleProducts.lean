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
# Three product readings from an affine address map

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan recovers affine coefficients
from two named outputs. The product-only measurements and the exact ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AffineAddressTriangleProducts
variable {F : Type*} [Field F]

/-- **Affine address map in normalized key coordinates.** Its values at the first
two keys, represented by zero and one, are $u$ and $v$. The third key has a coordinate
different from both zero and one. No multiplicative or additive coefficient is fixed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan assigns field addresses using
affine maps. The endpoint parametrization used for product measurements is defined here. -/
def address (u v x : F) := (1-x)*u+x*v

/-- **Three edge products determine the address map up to a common sign.**
Normalize two distinct field keys to zero and one, and let the third key have coordinate
$t$ different from both. Observe products at the three pairs, even when some addresses
vanish. Two sets of endpoint addresses give the same observations exactly when they agree
or are simultaneous negatives. In contrast, even two product readings through a common
anchor cannot distinguish the zero map from a nonzero map that vanishes there.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan proves independence for named
affine outputs. The triangle-product recovery and the two-product obstruction are proved here. -/
theorem identify (t : F) (nz : t ≠ 0) (other : t ≠ 1) :
    let report := fun u v : F ↦ (u*v,u*address u v t,v*address u v t)
    (∀ u v U V,report u v=report U V ↔ (u=U ∧ v=V) ∨ (u= -U ∧ v= -V)) ∧
      (∀ x y z : F,x≠y → (x-x)*(y-x)=0 ∧ (x-x)*(z-x)=0 ∧ y-x≠0) ∧
      ∀ x y a b k : F,x≠y → address (a*x+b) (a*y+b) ((k-x)/(y-x))=a*k+b := by
  intro report; constructor
  · intro u v U V; constructor
    · intro obs
      have uv := congrArg Prod.fst obs
      have uw := congrArg (fun q : F × F × F ↦ q.2.1) obs
      have vw := congrArg (fun q : F × F × F ↦ q.2.2) obs
      change u*v=U*V at uv; dsimp only [report,address] at uw vw
      have usq : u^2=U^2 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr other.symm : 1-t≠0); linear_combination uw-t*uv
      have vsq : v^2=V^2 := by
        apply mul_left_cancel₀ nz; linear_combination vw-(1-t)*uv
      have root (a b : F) (h : a^2=b^2) : a=b ∨ a= -b := by
        have f : (a-b)*(a+b)=0 := by linear_combination h
        exact (mul_eq_zero.mp f).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
      rcases root u U usq with e|e
      · by_cases z : u=0
        · rcases root v V vsq with v'|v'
          · exact Or.inl ⟨e,v'⟩
          · exact Or.inr ⟨by simp [← e,z],v'⟩
        · rw [← e] at uv; exact Or.inl ⟨e,mul_left_cancel₀ z uv⟩
      · by_cases z : u=0
        · rcases root v V vsq with v'|v'; swap; · exact Or.inr ⟨e,v'⟩
          have U0 : U=0 := by simpa [z] using e.symm
          exact Or.inl ⟨z.trans U0.symm,v'⟩
        · right; refine ⟨e,?_⟩; apply mul_left_cancel₀ z; rw [e] at uv ⊢; linear_combination uv
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · rfl
      · simp [report,address]; ring_nf; trivial
  · refine ⟨?_,?_⟩
    · intro x y z ne; simp [sub_ne_zero.mpr ne.symm]
    · intro x y a b k ne; dsimp [address]; field_simp [sub_ne_zero.mpr ne.symm]; ring

end MathlibExt.Combinatorics.AffineAddressTriangleProducts
