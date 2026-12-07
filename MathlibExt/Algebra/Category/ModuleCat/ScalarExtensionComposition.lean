/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarExtensionHomology
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar-extension composition in independent original worlds

The native balanced cancellation identifies direct extension along
R → S → T with successive native module extensions. Ring and carrier
universes are independent in their actual common carrier world.
Pure tensors retain their actual scalar values. No scalar-flatness
hypothesis or output comparison is supplied.

The comparison is the existing native cancellation equivalence,
written as a natural isomorphism of the original module functors.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open scoped TensorProduct ModuleCat.ChangeOfRings

universe u v w x

namespace ModuleCat.ScalarBaseChange

variable {R : Type u} {S : Type v} {T : Type w}
  [CommRing R] [CommRing S] [CommRing T]
local notation "MR" => ModuleCat.{max u v w x} R
local notation "MT" => ModuleCat.{max u v w x} T

/-- Native direct and successive scalar extensions agree in all original scalar/carrier worlds. -/
def extensionCompIso (f : R →+* S) (g : S →+* T) :
    (ModuleCat.extendScalars (g.comp f) : MR ⥤ MT) ≅
      ModuleCat.extendScalars f ⋙ ModuleCat.extendScalars g := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra S T := g.toAlgebra
  letI : Algebra R T := (g.comp f).toAlgebra
  letI : IsScalarTower R S T :=
    ⟨fun r s t => by
      change g (f r * s) * t = g (f r) * (g s * t)
      rw [map_mul, mul_assoc]⟩
  refine NatIso.ofComponents
    (fun M => (AlgebraTensorModule.cancelBaseChange R S T T M).symm.toModuleIso) ?_
  intro M N h
  apply ModuleCat.ExtendScalars.hom_ext
  intro m
  rfl

/-- The actual direct coefficient is retained when inserting the intermediate scalar unit. -/
@[simp] theorem extensionCompIso_hom_tmul (f : R →+* S) (g : S →+* T)
    (M : MR) (t : T) (m : M) :
    ((extensionCompIso f g).hom.app M).hom (t ⊗ₜ[R,g.comp f] m) =
      t ⊗ₜ[S,g] ((1 : S) ⊗ₜ[R,f] m) := rfl

/-- The actual intermediate scalar coefficient is multiplied into the final coefficient. -/
@[simp] theorem extensionCompIso_inv_tmul (f : R →+* S) (g : S →+* T)
    (M : MR) (t : T) (s : S) (m : M) :
    ((extensionCompIso f g).inv.app M).hom
        (t ⊗ₜ[S,g] (s ⊗ₜ[R,f] m)) = (g s * t) ⊗ₜ[R,g.comp f] m := rfl

/-- Every actual original module map commutes with native direct-to-successive scalar extension. -/
@[reassoc]
theorem extensionCompIso_hom_naturality (f : R →+* S) (g : S →+* T)
    {M N : MR} (h : M ⟶ N) :
    (ModuleCat.extendScalars (g.comp f)).map h ≫ (extensionCompIso f g).hom.app N =
      (extensionCompIso f g).hom.app M ≫
        (ModuleCat.extendScalars g).map ((ModuleCat.extendScalars f).map h) :=
  (extensionCompIso f g).hom.naturality h

/-- The inverse actual balanced cancellation retains the same original module map. -/
@[reassoc]
theorem extensionCompIso_inv_naturality (f : R →+* S) (g : S →+* T)
    {M N : MR} (h : M ⟶ N) :
    (ModuleCat.extendScalars g).map ((ModuleCat.extendScalars f).map h) ≫
        (extensionCompIso f g).inv.app N =
      (extensionCompIso f g).inv.app M ≫ (ModuleCat.extendScalars (g.comp f)).map h :=
  (extensionCompIso f g).inv.naturality h

end ModuleCat.ScalarBaseChange
