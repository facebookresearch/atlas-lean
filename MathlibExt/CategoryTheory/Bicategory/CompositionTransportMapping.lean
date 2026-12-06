/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.CompositionTransportRoutes

/-!
# Functorial change of actual binary composition choices

An original genuine pseudofunctor is transported through the proved
identity-on-Hom comparisons. Both its original maps and all its specified
unit/compositor data are retained. Choice changes and composition cancel
their actual intermediate comparison Isos.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u₁ u₂ u₃ v₁ v₂ v₃ w₁ w₂ w₃
open CategoryTheory CategoryTheory.Bicategory
namespace CategoryTheory.Bicategory.CompositionTransport
variable {B : Type u₁} [Bicategory.{w₁,v₁} B]
  {C : Type u₂} [Bicategory.{w₂,v₂} C]
  {D : Type u₃} [Bicategory.{w₃,v₃} D]

/-- Returning from the tag to the original bicategory cancels the same actual binary Isos. -/
theorem lift_forget (d : Data (B := B)) :
    (lift d).comp (forget d) = Pseudofunctor.id B := by
  apply Pseudofunctor.ext' (by rfl)
  · intro a
    apply heq_of_eq
    apply Iso.ext
    exact Category.id_comp _
  · intro a b c f g
    apply heq_of_eq
    apply Iso.ext
    exact Iso.hom_inv_id_app _ _

/-- Transport an actual original pseudofunctor using only the proved choice comparisons. -/
def transport (F : Pseudofunctor B C) (d : Data (B := B)) (e : Data (B := C)) :
    Pseudofunctor (Obj d) (Obj e) := ((forget d).comp F).comp (lift e)

/-- The transported map retains the actual original two-cell image. -/
theorem transport_map₂ (F : Pseudofunctor B C) (d : Data (B := B)) (e : Data (B := C))
    {a b : Obj d} {f g : a ⟶ b} (η : f ⟶ g) : (transport F d e).map₂ η = F.map₂ η := rfl

/-- The transported object is the individually tagged original object image. -/
theorem transport_obj (F : Pseudofunctor B C) (d : Data (B := B)) (e : Data (B := C))
    (a : Obj d) : (transport F d e).obj a = ⟨F.obj a.value⟩ := rfl

/-- The original specified unit Iso stays exact under composition transport. -/
theorem transport_mapId (F : Pseudofunctor B C) (d : Data (B := B)) (e : Data (B := C))
    (a : Obj d) : (transport F d e).mapId a = F.mapId a.value := by
  apply Iso.ext
  change (F.map₂ (𝟙 (𝟙 a.value)) ≫ (F.mapId a.value).hom) ≫
      (𝟙 (𝟙 (F.obj a.value))) = (F.mapId a.value).hom
  rw [F.map₂_id,Category.id_comp,Category.comp_id]

/-- The binary comparison uses the original specified compositor between the two actual choice Isos. -/
theorem transport_mapComp (F : Pseudofunctor B C) (d : Data (B := B)) (e : Data (B := C))
    {a b c : Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    (transport F d e).mapComp f g =
      F.map₂Iso ((d.comparison a.value b.value c.value).app (f,g)).symm ≪≫
        F.mapComp f g ≪≫ (e.comparison (F.obj a.value) (F.obj b.value) (F.obj c.value)).app
          (F.map f,F.map g) := by
  apply Iso.ext
  change (F.map₂ ((d.comparison a.value b.value c.value).inv.app (f,g)) ≫
      (F.mapComp f g).hom) ≫
      (e.comparison (F.obj a.value) (F.obj b.value) (F.obj c.value)).hom.app (F.map f,F.map g) =
    F.map₂ ((d.comparison a.value b.value c.value).inv.app (f,g)) ≫
      (F.mapComp f g).hom ≫
      (e.comparison (F.obj a.value) (F.obj b.value) (F.obj c.value)).hom.app (F.map f,F.map g)
  exact Category.assoc _ _ _

/-- Transport preserves the identity map with its actual original unit data. -/
theorem transport_id (d : Data (B := B)) :
    transport (Pseudofunctor.id B) d d = Pseudofunctor.id (Obj d) := by
  unfold transport
  rw [Pseudofunctor.comp_id']
  exact compare_refl d

/-- Composing transported actual pseudofunctors cancels the intermediate choice on all data. -/
theorem transport_comp (F : Pseudofunctor B C) (G : Pseudofunctor C D)
    (d : Data (B := B)) (e : Data (B := C)) (t : Data (B := D)) :
    (transport F d e).comp (transport G e t) = transport (F.comp G) d t := by
  unfold transport
  simp only [Pseudofunctor.comp_assoc]
  rw [← Pseudofunctor.comp_assoc (lift e) (forget e) (G.comp (lift t)),
    lift_forget,Pseudofunctor.id_comp']

/-- Changing both actual inverse families commutes with the same original pseudofunctor. -/
theorem transport_choice (F : Pseudofunctor B C)
    (d d' : Data (B := B)) (e e' : Data (B := C)) :
    ((compare d d').comp (transport F d' e')).comp (compare e' e) = transport F d e := by
  unfold compare transport
  simp only [Pseudofunctor.comp_assoc]
  rw [← Pseudofunctor.comp_assoc (lift d') (forget d')
      (F.comp ((lift e').comp ((forget e').comp (lift e)))),
    lift_forget,Pseudofunctor.id_comp']
  rw [← Pseudofunctor.comp_assoc (lift e') (forget e') (lift e),
    lift_forget,Pseudofunctor.id_comp']

end CategoryTheory.Bicategory.CompositionTransport
