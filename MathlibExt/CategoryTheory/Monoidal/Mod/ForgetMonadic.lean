/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Mod.ColimitsFree
public import MathlibExt.CategoryTheory.Monoidal.Mod.Functor
public import Mathlib.CategoryTheory.Monad.Monadicity

/-!
# Monadicity of the existing internal-module forgetful functor

The monadic structure retains `Mod.free` and the entire existing
`Mod.freeForgetAdjunction`. Reflexive coequalizers are constructed by the
existing tensor-monad equivalence, under exactly the required preservation
hypothesis on `A ⊗ -`.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Obj

namespace CategoryTheory.SymmetricLaxModuleTransport

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (A : C) [MonObj A] [HasCoequalizers C]
  [Monad.PreservesColimitOfIsReflexivePair (tensorLeft A)]

/-- Reflexive module coequalizers are created on the existing carriers. -/
theorem moduleHasReflexiveCoequalizers :
    HasReflexiveCoequalizers (Mod C A) where
  has_coeq {M N} f g _ := by
    let : CreatesColimit (parallelPair f g)
        (Mod.forget (D := C) A) :=
      Mod.forgetCreatesReflexiveCoequalizers A f g
    exact hasColimit_of_created (parallelPair f g)
      (Mod.forget (D := C) A)

/-- The existing module forgetful functor is monadic. -/
@[instance_reducible]
def moduleForgetMonadic :
    MonadicRightAdjoint (Mod.forget (D := C) A) := by
  letI : HasReflexiveCoequalizers (Mod C A) :=
    moduleHasReflexiveCoequalizers A
  letI : (Mod.forget (D := C) A).ReflectsIsomorphisms :=
    { reflects {M N} f hf := by
        let : IsIso f.hom := hf
        let e : M ≅ N :=
          Mod.isoOfUnderlyingIso (asIso f.hom)
            (IsModHom.smul_hom (A := A) (f := f.hom))
        have he : e.hom = f := by
          apply Mod.hom_ext
          rfl
        rw [← he]
        exact e.isIso_hom }
  letI : Monad.PreservesColimitOfIsReflexivePair
      (Mod.forget (D := C) A) :=
    { out := fun {M N} f g _ => by
        let : CreatesColimit (parallelPair f g)
            (Mod.forget (D := C) A) :=
          Mod.forgetCreatesReflexiveCoequalizers A f g
        infer_instance }
  exact
    Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms
      (Mod.freeForgetAdjunction A)

/-- The monadic provider keeps the original free functor. -/
theorem moduleForgetMonadic_left :
    (moduleForgetMonadic A).L = Mod.free A :=
  rfl

/-- The monadic provider keeps the entire original adjunction. -/
theorem moduleForgetMonadic_adj :
    (moduleForgetMonadic A).adj = Mod.freeForgetAdjunction A :=
  rfl

end CategoryTheory.SymmetricLaxModuleTransport

end
