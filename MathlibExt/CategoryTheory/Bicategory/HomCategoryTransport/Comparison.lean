/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.CategoryTheory.Bicategory.HomCategoryTransport.Coherence
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.SpecifiedLocalInversePseudofunctor

/-!
# Genuine pseudofunctors for the chosen Hom presentations

The forward action uses every given Hom functor and the actual counits.
Its coherence is proved by the native constraint readbacks. The backward
action reuses the canonical specified-local-inverse constructor with the
same chosen equivalences, original object section and both endpoint legs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe uB vB wB vH wH

open CategoryTheory CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.HomCategoryTransport

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {H : B → B → Type vH} [∀ a b, Category.{wH} (H a b)]
variable (d : Data H)

/-- The same entire mapped associator in the four-compositor pseudofunctor field format. -/
theorem forward_associator_word {a b c e : Obj d}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ e) :
    (Obj.forward d a e).map (Obj.associator d f g h).hom =
      (Obj.binary d (f ≫ g) h).hom ≫
        (Obj.binary d f g).hom ▷ (Obj.forward d c e).obj h ≫
          (α_ ((Obj.forward d a b).obj f) ((Obj.forward d b c).obj g)
            ((Obj.forward d c e).obj h)).hom ≫
          (Obj.forward d a b).obj f ◁ (Obj.binary d g h).inv ≫
            (Obj.binary d f (g ≫ h)).inv := by
  have hm := congrArg Iso.hom (Obj.forward_associatorIso d f g h)
  simp only [Obj.leftChart, Obj.rightChart, Obj.leftInside, Obj.rightInside,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_inv, Category.assoc] at hm
  exact hm

/-- The complete forward pseudofunctor retains the actual forward Hom actions and counits. -/
def forwardPseudofunctor : Obj d ⥤ᵖ B where
  toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (fun a : Obj d => a.value) (Obj.forward d)
  mapId a := Obj.identityComparison d a
  mapComp f g := Obj.binary d f g
  map₂_whisker_left := fun {_ _ _} f {_ _} η => Obj.forward_whiskerLeft d f η
  map₂_whisker_right := fun {_ _ _} {_ _} η h => Obj.forward_whiskerRight d η h
  map₂_associator f g h := forward_associator_word d f g h
  map₂_left_unitor f := Obj.forward_leftUnitor d f
  map₂_right_unitor f := Obj.forward_rightUnitor d f

/-- The entire forward Hom functor is the originally supplied functor. -/
theorem forwardPseudofunctor_homFunctor (a b : Obj d) :
    (forwardPseudofunctor d).toPrelaxFunctor.mapFunctor a b =
      (d.equivalence a.value b.value).functor :=
  PrelaxFunctor.mkOfHomFunctors_mapFunctor (fun a : Obj d => a.value) (Obj.forward d) a b

/-- The whole identity comparison is the same original counit. -/
theorem forwardPseudofunctor_mapId (a : Obj d) :
    (forwardPseudofunctor d).mapId a = Obj.identityComparison d a := rfl

/-- The whole compositor preserves the chosen counit at the original binary composite. -/
theorem forwardPseudofunctor_mapComp {a b c : Obj d} (f : a ⟶ b) (g : b ⟶ c) :
    (forwardPseudofunctor d).mapComp f g = Obj.binary d f g := rfl

/-- The original object section and the same local equivalences supply the inverse input. -/
def specifiedLocalInverse :
    Pseudofunctor.SpecifiedLocalInverse (forwardPseudofunctor d) where
  obj a := ⟨a⟩
  obj_section a := rfl
  homEquivalence a b := d.equivalence a b
  hom_forward a b := by
    change (d.equivalence a b).functor =
      (forwardPseudofunctor d).toPrelaxFunctor.mapFunctor ⟨a⟩ ⟨b⟩ ⋙ 𝟭 _
    rw [forwardPseudofunctor_homFunctor]
    rfl

/-- The canonical inverse constructor gives a complete backward pseudofunctor. -/
def backwardPseudofunctor : B ⥤ᵖ Obj d :=
  (specifiedLocalInverse d).pseudofunctor

/-- The complete backward Hom action retains the same chosen inverse functor. -/
theorem backwardPseudofunctor_homFunctor (a b : B) :
    (backwardPseudofunctor d).toPrelaxFunctor.mapFunctor a b =
      (d.equivalence a b).inverse := rfl

end CategoryTheory.Bicategory.HomCategoryTransport
