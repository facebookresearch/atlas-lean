/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.ProjectiveProduct.Complex
public import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic

/-!
# Reading and filling homogeneous coordinates of the projective product
-/

public noncomputable section
namespace CellularHomology.ProjectiveProduct
local notation "extend₀" => Function.ExtendByZero.hom _ Subtype.val
variable {m n : ℕ} {A : Type} [AddCommGroup A]

@[expose]
def src (co : Bool) (a : Arrow m n) : Position m n := if co then .lower a else .upper a
@[expose]
def dst (co : Bool) (a : Arrow m n) : Position m n := if co then .upper a else .lower a
lemma adjacent (co : Bool) (a : Arrow m n) : grade co (src co a) = grade co (dst co a) + 1 := by
  cases co <;> simp [grade, src, dst, weight]

lemma by_positions (co : Bool) {P : Position m n → Prop} (hf : ∀ i j, P (.single i j))
    (ht : ∀ a, P (dst co a)) (hs : ∀ a, P (src co a)) : ∀ z, P z := by
  cases co <;> rintro (⟨i,j⟩ | a | a) <;> first | apply hf | apply hs | apply ht

lemma normal_dst (co : Bool) (x : Position m n → A) (a : Arrow m n) :
    normal co x (dst co a) = 2 • x (src co a) := by cases co <;> rfl
lemma normal_src (co : Bool) (x : Position m n → A) (a : Arrow m n) :
    normal co x (src co a) = 0 := by cases co <;> rfl

abbrev Free (m n : ℕ) (co : Bool) (d : ℤ) :=
  {ij : Lone m × Lone n // grade co (.single ij.1 ij.2) = d}
abbrev Target (m n : ℕ) (co : Bool) (d : ℤ) := {a : Arrow m n // grade co (dst co a) = d}

lemma extend_read {I : Type} {p : I → Prop} [DecidablePred p] (f : Subtype p → A) (i : I) :
    extend₀ f i = if h : p i then f ⟨i,h⟩ else 0 := by
  change Function.extend Subtype.val f 0 i = _
  by_cases h : p i
  · rw [dite_eq_left h]; exact Subtype.val_injective.extend_apply f 0 ⟨i,h⟩
  · rw [dite_eq_right h]; exact Function.extend_apply' (f := (Subtype.val : Subtype p → I)) f
      (0 : I → A) i (by rintro ⟨v,rfl⟩; exact h v.property)

@[expose]
def assemble (co : Bool) (f : Lone m × Lone n → A) (t s : Arrow m n → A) :
    Position m n → A
  | .single i j => f (i,j)
  | .lower a => if co then s a else t a
  | .upper a => if co then t a else s a

omit [AddCommGroup A] in
lemma assemble_single (co : Bool) (f : Lone m × Lone n → A) (t s) (i j) :
    assemble co f t s (.single i j) = f (i,j) := rfl
omit [AddCommGroup A] in
lemma assemble_dst (co : Bool) (f : Lone m × Lone n → A) (t s) (a) :
    assemble co f t s (dst co a) = t a := by cases co <;> rfl
omit [AddCommGroup A] in
lemma assemble_src (co : Bool) (f : Lone m × Lone n → A) (t s) (a) :
    assemble co f t s (src co a) = s a := by cases co <;> rfl

abbrev Marks (m n : ℕ) (co : Bool) (d : ℤ) (A B : Type) :=
  (Free m n co d → A) × (Target m n co d → B)

@[expose]
def marked (co : Bool) (d : ℤ) (z : Marks m n co d A A) : piece m n A co d :=
  ⟨assemble co (extend₀ z.1) (extend₀ z.2) 0, by
    refine by_positions co ?_ ?_ ?_
    · intro i j h; rw [assemble_single, extend_read, dite_eq_right h]
    · intro a h; rw [assemble_dst, extend_read, dite_eq_right h]
    · intro a _; rw [assemble_src]; rfl⟩

lemma marked_free (co : Bool) (d : ℤ) (z : Marks m n co d A A) (i j) :
    (marked co d z).val (.single i j) = extend₀ z.1 (i,j) := by rfl
lemma marked_dst (co : Bool) (d : ℤ) (z : Marks m n co d A A) (a) :
    (marked co d z).val (dst co a) = extend₀ z.2 a := assemble_dst ..
lemma marked_src (co : Bool) (d : ℤ) (z : Marks m n co d A A) (a) :
    (marked co d z).val (src co a) = 0 := assemble_src ..

-- Put a coefficient on each source one degree above its target.
def preimage (co : Bool) (d : ℤ) (w : Target m n co d → A) : piece m n A co (d + 1) :=
  ⟨assemble co 0 0 (extend₀ w), by
    refine by_positions co ?_ ?_ ?_
    · intro i j _; rfl
    · intro a _; rw [assemble_dst]; rfl
    · intro a h; rw [assemble_src, extend_read]; apply dite_eq_right
      intro e; exact h (by rw [adjacent, e])⟩
lemma preimage_src (co : Bool) (d : ℤ) (w : Target m n co d → A) (a) :
    (preimage co d w).val (src co a) = extend₀ w a := assemble_src ..

end CellularHomology.ProjectiveProduct
