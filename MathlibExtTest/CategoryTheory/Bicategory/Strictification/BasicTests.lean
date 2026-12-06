/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

import MathlibExt.CategoryTheory.Bicategory.Strictification.Biequivalence

/-!
# Public API tests for bicategory string strictification

These tests consume the complete public core only through its final
`Biequivalence` module.  They retain independent object, one-cell, and
two-cell universes and never install the string bicategory globally.
-/

namespace MathlibExtTest.Bicategory.Strictification

open CategoryTheory Quiver
open CategoryTheory.Bicategory
open CategoryTheory.Bicategory.StrictificationHom

universe w v u

variable {B : Type u} [instB : Bicategory.{w, v} B]

section StrictValue

variable {a b c d : B}

example (p : HomCategory a b) :
    (Path.nil : HomCategory a a).comp p = p := by
  let S := @stringBicategory B instB
  let instS : Bicategory.{w, max u v} (Paths B) := S
  exact (@stringStrict B instB).id_comp p

example (p : HomCategory a b) :
    p.comp (Path.nil : HomCategory b b) = p := by
  let S := @stringBicategory B instB
  let instS : Bicategory.{w, max u v} (Paths B) := S
  exact (@stringStrict B instB).comp_id p

example (p : HomCategory a b) (q : HomCategory b c)
    (r : HomCategory c d) :
    (p.comp q).comp r = p.comp (q.comp r) := by
  let S := @stringBicategory B instB
  let instS : Bicategory.{w, max u v} (Paths B) := S
  exact (@stringStrict B instB).assoc p q r

example (p : HomCategory a b) :
    (@stringBicategory B instB).leftUnitor p =
      eqToIso (C := HomCategory a b) (Path.nil_comp p) :=
  stringBicategory_leftUnitor a b p

example (p : HomCategory a b) :
    (@stringBicategory B instB).rightUnitor p =
      eqToIso (C := HomCategory a b) (Path.comp_nil p) :=
  stringBicategory_rightUnitor a b p

example (p : HomCategory a b) (q : HomCategory b c)
    (r : HomCategory c d) :
    (@stringBicategory B instB).associator p q r =
      eqToIso (C := HomCategory a d) (Path.comp_assoc p q r) :=
  stringBicategory_associator a b c d p q r

example (p : HomCategory a b) {q q' : HomCategory b c} (η : q ⟶ q') :
    (@stringBicategory B instB).whiskerLeft p η =
      (concatWhiskerLeftFunctor a b c p).map η :=
  stringBicategory_whiskerLeft a b c p η

example {p p' : HomCategory a b} (η : p ⟶ p') (q : HomCategory b c) :
    (@stringBicategory B instB).whiskerRight η q =
      (concatWhiskerRightFunctor a b c q).map η :=
  stringBicategory_whiskerRight a b c η q

end StrictValue

section Pseudofunctors

variable {a b c : B}

example : (@evaluationPseudofunctor B instB).obj (a : Paths B) = a :=
  evaluationPseudofunctor_obj a

example (p : HomCategory a b) :
    (@evaluationPseudofunctor B instB).map p = pathEval p :=
  evaluationPseudofunctor_map p

example {p q : HomCategory a b} (η : p ⟶ q) :
    (@evaluationPseudofunctor B instB).map₂ η = η.hom :=
  evaluationPseudofunctor_map₂ η

example :
    @Pseudofunctor.mapId
        (Paths B) (@stringBicategory B instB) B instB
        (@evaluationPseudofunctor B instB) (a : Paths B) =
      structuralPathMapId a :=
  evaluationPseudofunctor_mapId a

example (p : HomCategory a b) (q : HomCategory b c) :
    @Pseudofunctor.mapComp
        (Paths B) (@stringBicategory B instB) B instB
        (@evaluationPseudofunctor B instB)
        (a : Paths B) (b : Paths B) (c : Paths B) p q =
      pathEvalConcatIso p q :=
  evaluationPseudofunctor_mapComp p q

example : (@singletonPseudofunctor B instB).obj a = (a : Paths B) :=
  singletonPseudofunctor_obj a

example (f : a ⟶ b) :
    (@singletonPseudofunctor B instB).map f = f.toPath :=
  singletonPseudofunctor_map f

example {f g : a ⟶ b} (η : f ⟶ g) :
    (@singletonPseudofunctor B instB).map₂ η =
      (singletonFunctor a b).map η :=
  singletonPseudofunctor_map₂ η

example :
    @Pseudofunctor.mapId
        B instB (Paths B) (@stringBicategory B instB)
        (@singletonPseudofunctor B instB) a = singletonMapId a :=
  singletonPseudofunctor_mapId a

example (f : a ⟶ b) (g : b ⟶ c) :
    @Pseudofunctor.mapComp
        B instB (Paths B) (@stringBicategory B instB)
        (@singletonPseudofunctor B instB) a b c f g = singletonMapComp f g :=
  singletonPseudofunctor_mapComp f g

example (f : a ⟶ b) :
    (@evaluationPseudofunctor B instB).map
        ((@singletonPseudofunctor B instB).map f) = 𝟙 a ≫ f := by
  change (@evaluationPseudofunctor B instB).map
    (X := (a : Paths B)) (Y := (b : Paths B)) f.toPath = 𝟙 a ≫ f
  exact evaluationPseudofunctor_map_singleton f

example {f g : a ⟶ b} (η : f ⟶ g) :
    (@evaluationPseudofunctor B instB).map₂
        ((@singletonPseudofunctor B instB).map₂ η) = 𝟙 a ◁ η :=
  rfl

end Pseudofunctors

section UnequalWords

variable (a : B)

example :
    (Path.nil : HomCategory a a) ≠ (𝟙 a).toPath :=
  empty_ne_singleton_identity a

example :
    @Iso (HomCategory a a)
        (inferInstanceAs (Category.{w}
          (InducedCategory
            (@Quiver.Hom B instB.toCategoryStruct.toQuiver a a)
            (@pathEval B instB a a))))
        (Path.nil : HomCategory a a) (𝟙 a).toPath :=
  emptyIdentityIso a

example :
    singletonMapId a = (emptyIdentityIso a).symm :=
  rfl

example :
    (@evaluationPseudofunctor B instB).map₂ (emptyIdentityIso a).hom =
      (λ_ (𝟙 a)).inv :=
  evaluationPseudofunctor_empty_identity_image a

end UnequalWords

section Biequivalences

example :
    @Pseudofunctor.IsBiequivalence
      (Paths B) (@stringBicategory B instB) B instB
      (@evaluationPseudofunctor B instB) :=
  evaluationPseudofunctor_isBiequivalence

example :
    @Pseudofunctor.IsBiequivalence
      B instB (Paths B) (@stringBicategory B instB)
      (@singletonPseudofunctor B instB) :=
  singletonPseudofunctor_isBiequivalence

example (a b : B) :
    @PrelaxFunctor.mapFunctor
        (Paths B) (@stringBicategory B instB) B instB
        (@Pseudofunctor.toPrelaxFunctor
          (Paths B) (@stringBicategory B instB) B instB
          (@evaluationPseudofunctor B instB))
        (a : Paths B) (b : Paths B) = (homEquivalence a b).functor :=
  evaluationPseudofunctor_chosen_local_functor a b

example (a b : B) :
    @PrelaxFunctor.mapFunctor
        B instB (Paths B) (@stringBicategory B instB)
        (@Pseudofunctor.toPrelaxFunctor
          B instB (Paths B) (@stringBicategory B instB)
          (@singletonPseudofunctor B instB)) a b =
      (homEquivalence a b).inverse :=
  singletonPseudofunctor_chosen_local_functor a b

#check evaluationPseudofunctor_chosen_local_data
#check singletonPseudofunctor_chosen_local_data

example (a b : B) (p : HomCategory a b) :
    (evaluationFunctor a b).map ((unitIso a b).hom.app p) ≫
        (counitIso a b).hom.app (pathEval p) = 𝟙 (pathEval p) :=
  homEquivalence_functor_triangle a b p

example (a b : B) (f : a ⟶ b) :
    (unitIso a b).hom.app ((singletonFunctor a b).obj f) ≫
        (singletonFunctor a b).map ((counitIso a b).hom.app f) =
      𝟙 ((singletonFunctor a b).obj f) :=
  homEquivalence_inverse_triangle a b f

#check evaluationPseudofunctor_local_unit_triangle

end Biequivalences

/- These guards are intentionally limited to the principal public values.
Their messages must be refreshed from the first exact production-module run
if declaration names or axiom ordering change during mechanical extraction. -/

/--
info: 'CategoryTheory.Bicategory.StrictificationHom.stringBicategory' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (info, whitespace := lax) in
#print axioms CategoryTheory.Bicategory.StrictificationHom.stringBicategory

/--
info: 'CategoryTheory.Bicategory.StrictificationHom.evaluationPseudofunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (info, whitespace := lax) in
#print axioms CategoryTheory.Bicategory.StrictificationHom.evaluationPseudofunctor

/--
info: 'CategoryTheory.Bicategory.StrictificationHom.singletonPseudofunctor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (info, whitespace := lax) in
#print axioms CategoryTheory.Bicategory.StrictificationHom.singletonPseudofunctor

/--
info: 'CategoryTheory.Bicategory.StrictificationHom.evaluationPseudofunctor_isBiequivalence'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (info, whitespace := lax) in
#print axioms CategoryTheory.Bicategory.StrictificationHom.evaluationPseudofunctor_isBiequivalence

/--
info: 'CategoryTheory.Bicategory.StrictificationHom.singletonPseudofunctor_isBiequivalence'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (info, whitespace := lax) in
#print axioms CategoryTheory.Bicategory.StrictificationHom.singletonPseudofunctor_isBiequivalence

end MathlibExtTest.Bicategory.Strictification
