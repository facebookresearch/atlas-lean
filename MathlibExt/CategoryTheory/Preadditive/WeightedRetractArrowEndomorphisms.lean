/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedRetractEndCompression

/-!
# Original endomorphisms compared through native arrow retracts

A native arrow retract factors its smaller arrow through the original larger arrow. For
endomorphisms whose left and right comparison maps agree, the larger endomorphism commutes
with the actual object-retract projector and compresses to the smaller one. This earns the
centralizer action from actual comparison data rather than an expected compression law.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe u v

variable {C : Type u} [Category.{v} C]

/-- **A native arrow retract retains its original three-arrow factorization.**
For an actual retract of arrows $f:X\to Y$ and $g:X'\to Y'$, the native comparison
maps satisfy $f=t_Y\circ g\circ s_X$. The original arrow squares and target retraction equation earn
this formula; no factorization outcome is supplied.

Source: derived here.
-/
theorem retractArrow_factor {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (a : RetractArrow f g) : f = a.i.left ≫ g ≫ a.r.right := by
  calc
    f = f ≫ (a.i.right ≫ a.r.right) := by rw [a.retract_right, Category.comp_id]
    _ = (f ≫ a.i.right) ≫ a.r.right := (Category.assoc _ _ _).symm
    _ = (a.i.left ≫ g) ≫ a.r.right := by rw [← a.i_w]
    _ = a.i.left ≫ g ≫ a.r.right := Category.assoc _ _ _

/-- **An actual endomorphism retract earns commutation with its object-retract projector.**
For preadditive $C$, endomorphisms $f$ of $X$ and $g$ of $Y$, and a native arrow retract
whose left and right maps agree, the larger $g$ commutes with the actual projector $s\circ t$ on
$Y$. Both commutation squares are fields of the given arrow retract.

Source: derived here.
-/
theorem retractArrow_end_mem_centralizer [Preadditive C] {X Y : C}
    {f : X ⟶ X} {g : Y ⟶ Y} (a : RetractArrow f g)
    (hi : a.i.left = a.i.right) (hr : a.r.left = a.r.right) :
    End.of g ∈ Subring.centralizer ({retractEndProjector a.left} : Set (End Y)) := by
  rw [Subring.mem_centralizer_iff]
  intro p hp
  have hp' : p = retractEndProjector a.left := Set.mem_singleton_iff.mp hp
  subst p
  apply End.ext
  change g ≫ (a.r.left ≫ a.i.left) = (a.r.left ≫ a.i.left) ≫ g
  calc
    g ≫ (a.r.left ≫ a.i.left) = (g ≫ a.r.left) ≫ a.i.left :=
      (Category.assoc _ _ _).symm
    _ = (a.r.left ≫ f) ≫ a.i.left := by
      exact congrArg (fun m : Y ⟶ X => m ≫ a.i.left)
        ((congrArg (fun m : Y ⟶ X => g ≫ m) hr).trans a.r_w.symm)
    _ = a.r.left ≫ (f ≫ a.i.left) := Category.assoc _ _ _
    _ = a.r.left ≫ (a.i.left ≫ g) := by
      exact congrArg (fun m : X ⟶ Y => a.r.left ≫ m)
        ((congrArg (fun m : X ⟶ Y => f ≫ m) hi).trans a.i_w.symm)
    _ = (a.r.left ≫ a.i.left) ≫ g := (Category.assoc _ _ _).symm

/-- **The original endomorphism arrow retract compresses its larger arrow to its smaller one.**
For preadditive $C$ and a native arrow retract $f\triangleleft g$ with equal left/right
comparison maps, compression through the actual object retract sends $g$ to $f$.
This follows from the native three-arrow factorization rather than a supplied action formula.

Source: derived here.
-/
theorem retractArrow_end_compression [Preadditive C] {X Y : C}
    {f : X ⟶ X} {g : Y ⟶ Y} (a : RetractArrow f g)
    (hr : a.r.left = a.r.right) :
    retractEndCompression a.left (End.of g) = End.of f := by
  apply End.ext
  change a.i.left ≫ g ≫ a.r.left = f
  rw [hr]
  exact (retractArrow_factor a).symm

end CategoryTheory.Limits.WeightedKernel
