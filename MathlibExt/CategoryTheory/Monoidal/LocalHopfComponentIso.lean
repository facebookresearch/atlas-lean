/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalHopfNatTrans

/-!
# Actual local isomorphism criteria for Hopf natural-transformation images

An image component is an isomorphism exactly when the original
natural-transformation component at that actual source carrier is
an isomorphism. Native forgetful reflection supplies the inverse
Hopf morphism; no inverse output map or output preservation law is
assumed.

A natural transformation may be noninvertible globally and still
give a natural isomorphism on a jointly supported source category
where its actual components are invertible.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.Hopf.LocalImage

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type uD} [Category.{vD} D] [MonoidalCategory D] [BraidedCategory D]
  (F G : C ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] [F.LaxBraided] [G.LaxBraided]
  [IsIso (ε F)] [IsIso (ε G)]
  (τ : F ⟶ G) [NatTrans.IsMonoidal τ]
  (A : Hopf C)
  [IsIso (μ F A.X A.X)] [IsIso (μ F A.X (A.X ⊗ A.X))]
  [IsIso (μ G A.X A.X)] [IsIso (μ G A.X (A.X ⊗ A.X))]

/-- The actual original component isomorphism earns the native image component isomorphism. -/
theorem component_isIso [IsIso (τ.app A.X)] : IsIso (component F G τ A) := by
  let forget : Hopf D ⥤ D := inducedFunctor Hopf.toBimon ⋙ Bimon.forget D
  letI : IsIso (forget.map (component F G τ A)) := by
    change IsIso (τ.app A.X)
    infer_instance
  exact isIso_of_reflects_iso (component F G τ A) forget

/-- Native Hopf image isomorphy is exactly the actual original component isomorphy. -/
theorem component_isIso_iff :
    IsIso (component F G τ A) ↔ IsIso (τ.app A.X) := by
  constructor
  · intro h
    letI := h
    let forget : Hopf D ⥤ D := inducedFunctor Hopf.toBimon ⋙ Bimon.forget D
    exact inferInstanceAs (IsIso (forget.map (component F G τ A)))
  · intro h
    letI := h
    exact component_isIso F G τ A

variable {A}

/-- Invertible original components on the actual joint source category give a native image natural isomorphism. -/
def componentNatIsoOnJoint
    [∀ A : JointSupported F G, IsIso (τ.app A.obj.X)] :
    intoLeft F G ⋙ functor F ≅ intoRight F G ⋙ functor G := by
  letI : ∀ A : JointSupported F G, IsIso ((componentNatTrans F G τ).app A) :=
    fun A => component_isIso F G τ A.obj
  exact NatIso.ofComponents (fun A => asIso ((componentNatTrans F G τ).app A))
    (fun h => (componentNatTrans F G τ).naturality h)

/-- The actual restricted comparison morphism remains the original component. -/
@[simp] theorem componentNatIsoOnJoint_hom_base
    [∀ A : JointSupported F G, IsIso (τ.app A.obj.X)] (A : JointSupported F G) :
    ((componentNatIsoOnJoint F G τ).hom.app A).hom.hom.hom = τ.app A.obj.X := rfl

end CategoryTheory.Hopf.LocalImage
