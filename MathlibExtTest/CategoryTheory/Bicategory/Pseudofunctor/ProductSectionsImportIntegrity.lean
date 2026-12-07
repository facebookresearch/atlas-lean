/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.SectionPseudofunctors
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.SectionReassociation
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.ProjectionRecords
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.PairAssociativity
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.PairStrongTrans
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ProdModificationIsos

/-!
# Product-section and paired-pseudofunctor import integrity

The factors are arbitrary weak bicategories at independent universe levels.
The examples retain complete pseudofunctors and transformation isomorphisms,
including both components of the fixed-axis unitors and compositors.
No strictness, normality or equality of the factor universes is assumed.
-/

noncomputable section

namespace CategoryTheory

open Bicategory Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

universe uA vA wA uB vB wB uC vC wC uD vD wD uE vE wE

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]
  {E : Type uE} [Bicategory.{wE, vE} E]

section FixedAxis

-- Both object assignments take values in the native functor bicategory.
example : C ⥤ᵖ (B ⥤ᵖ (B × C)) := Bicategory.Prod.sectLPseudofunctor B C

example : B ⥤ᵖ (C ⥤ᵖ (B × C)) := Bicategory.Prod.sectRPseudofunctor B C

example (c : C) :
    (Bicategory.Prod.sectLPseudofunctor B C).obj c =
      (Bicategory.Prod.sectL B c).toPseudofunctor :=
  Bicategory.Prod.sectLPseudofunctor_obj B C c

example (b : B) :
    (Bicategory.Prod.sectRPseudofunctor B C).obj b =
      (Bicategory.Prod.sectR b C).toPseudofunctor :=
  Bicategory.Prod.sectRPseudofunctor_obj B C b

example {c d : C} (m : c ⟶ d) :
    (Bicategory.Prod.sectL B c).toPseudofunctor ⟶
      (Bicategory.Prod.sectL B d).toPseudofunctor :=
  Bicategory.Prod.sectLStrongTrans m

example {b c : B} (m : b ⟶ c) :
    (Bicategory.Prod.sectR b C).toPseudofunctor ⟶
      (Bicategory.Prod.sectR c C).toPseudofunctor :=
  Bicategory.Prod.sectRStrongTrans m

example {c d : C} (m : c ⟶ d) (x : B) :
    (Bicategory.Prod.sectLStrongTrans m).app x = (𝟙 x, m) := rfl

example {b c : B} (m : b ⟶ c) (y : C) :
    (Bicategory.Prod.sectRStrongTrans m).app y = (m, 𝟙 y) := rfl

example {c d : C} (m : c ⟶ d) {x y : B} (f : x ⟶ y) :
    (Bicategory.Prod.sectLStrongTrans m).naturality f =
      Iso.prod ((ρ_ f) ≪≫ (λ_ f).symm) ((λ_ m) ≪≫ (ρ_ m).symm) := rfl

example {b c : B} (m : b ⟶ c) {x y : C} (f : x ⟶ y) :
    (Bicategory.Prod.sectRStrongTrans m).naturality f =
      Iso.prod ((λ_ m) ≪≫ (ρ_ m).symm) ((ρ_ f) ≪≫ (λ_ f).symm) := rfl

example {c d : C} (m : c ⟶ d) :
    (Bicategory.Prod.sectLPseudofunctor B C).map m =
      Bicategory.Prod.sectLStrongTrans m :=
  Bicategory.Prod.sectLPseudofunctor_map B C m

example {b c : B} (m : b ⟶ c) :
    (Bicategory.Prod.sectRPseudofunctor B C).map m =
      Bicategory.Prod.sectRStrongTrans m :=
  Bicategory.Prod.sectRPseudofunctor_map B C m

example {c d : C} {m n : c ⟶ d} (σ : m ⟶ n) :
    (Bicategory.Prod.sectLPseudofunctor B C).map₂ σ =
      Bicategory.Prod.sectLStrongTransMap σ :=
  Bicategory.Prod.sectLPseudofunctor_map₂ B C σ

example {b c : B} {m n : b ⟶ c} (σ : m ⟶ n) :
    (Bicategory.Prod.sectRPseudofunctor B C).map₂ σ =
      Bicategory.Prod.sectRStrongTransMap σ :=
  Bicategory.Prod.sectRPseudofunctor_map₂ B C σ

example {c d : C} {m n : c ⟶ d} (σ : m ⟶ n) (x : B) :
    (Bicategory.Prod.sectLStrongTransMap σ).as.app x = (𝟙 (𝟙 x), σ) :=
  Bicategory.Prod.sectLStrongTransMap_app σ x

example {b c : B} {m n : b ⟶ c} (σ : m ⟶ n) (y : C) :
    (Bicategory.Prod.sectRStrongTransMap σ).as.app y = (σ, 𝟙 (𝟙 y)) :=
  Bicategory.Prod.sectRStrongTransMap_app σ y

example {c d : C} (m : c ⟶ d) :
    Bicategory.Prod.sectLStrongTransMap (B := B) (𝟙 m) =
      𝟙 (Bicategory.Prod.sectLStrongTrans m) :=
  Bicategory.Prod.sectLStrongTransMap_id m

example {b c : B} (m : b ⟶ c) :
    Bicategory.Prod.sectRStrongTransMap (C := C) (𝟙 m) =
      𝟙 (Bicategory.Prod.sectRStrongTrans m) :=
  Bicategory.Prod.sectRStrongTransMap_id m

example {c d : C} {m n p : c ⟶ d} (σ : m ⟶ n) (τ : n ⟶ p) :
    Bicategory.Prod.sectLStrongTransMap (B := B) (σ ≫ τ) =
      Bicategory.Prod.sectLStrongTransMap σ ≫ Bicategory.Prod.sectLStrongTransMap τ :=
  Bicategory.Prod.sectLStrongTransMap_comp σ τ

example {b c : B} {m n p : b ⟶ c} (σ : m ⟶ n) (τ : n ⟶ p) :
    Bicategory.Prod.sectRStrongTransMap (C := C) (σ ≫ τ) =
      Bicategory.Prod.sectRStrongTransMap σ ≫ Bicategory.Prod.sectRStrongTransMap τ :=
  Bicategory.Prod.sectRStrongTransMap_comp σ τ

example (c d : C) :
    (c ⟶ d) ⥤ ((Bicategory.Prod.sectL B c).toPseudofunctor ⟶
      (Bicategory.Prod.sectL B d).toPseudofunctor) :=
  Bicategory.Prod.sectLStrongTransFunctor c d

example (b c : B) :
    (b ⟶ c) ⥤ ((Bicategory.Prod.sectR b C).toPseudofunctor ⟶
      (Bicategory.Prod.sectR c C).toPseudofunctor) :=
  Bicategory.Prod.sectRStrongTransFunctor b c

example {c d : C} {m n : c ⟶ d} (σ : m ⟶ n) :
    (Bicategory.Prod.sectLStrongTransFunctor (B := B) c d).map σ =
      Bicategory.Prod.sectLStrongTransMap σ := rfl

example {b c : B} {m n : b ⟶ c} (σ : m ⟶ n) :
    (Bicategory.Prod.sectRStrongTransFunctor (C := C) b c).map σ =
      Bicategory.Prod.sectRStrongTransMap σ := rfl

-- The stationary components of the compositors are inverse unitors, not identities.
example {c d e : C} (m : c ⟶ d) (n : d ⟶ e) :
    Bicategory.Prod.sectLStrongTrans (B := B) (m ≫ n) ≅
      Bicategory.Prod.sectLStrongTrans m ≫ Bicategory.Prod.sectLStrongTrans n :=
  Bicategory.Prod.sectLStrongTransComp m n

example {b c d : B} (m : b ⟶ c) (n : c ⟶ d) :
    Bicategory.Prod.sectRStrongTrans (C := C) (m ≫ n) ≅
      Bicategory.Prod.sectRStrongTrans m ≫ Bicategory.Prod.sectRStrongTrans n :=
  Bicategory.Prod.sectRStrongTransComp m n

example {c d e : C} (m : c ⟶ d) (n : d ⟶ e) (x : B) :
    (Bicategory.Prod.sectLStrongTransComp m n).hom.as.app x =
      ((ρ_ (𝟙 x)).inv, 𝟙 (m ≫ n)) :=
  Bicategory.Prod.sectLStrongTransComp_hom_app m n x

example {c d e : C} (m : c ⟶ d) (n : d ⟶ e) (x : B) :
    (Bicategory.Prod.sectLStrongTransComp m n).inv.as.app x =
      ((ρ_ (𝟙 x)).hom, 𝟙 (m ≫ n)) :=
  Bicategory.Prod.sectLStrongTransComp_inv_app m n x

example {b c d : B} (m : b ⟶ c) (n : c ⟶ d) (y : C) :
    (Bicategory.Prod.sectRStrongTransComp m n).hom.as.app y =
      (𝟙 (m ≫ n), (λ_ (𝟙 y)).inv) :=
  Bicategory.Prod.sectRStrongTransComp_hom_app m n y

example {b c d : B} (m : b ⟶ c) (n : c ⟶ d) (y : C) :
    (Bicategory.Prod.sectRStrongTransComp m n).inv.as.app y =
      (𝟙 (m ≫ n), (λ_ (𝟙 y)).hom) :=
  Bicategory.Prod.sectRStrongTransComp_inv_app m n y

example {c d e : C} (m : c ⟶ d) (n : d ⟶ e) :
    (Bicategory.Prod.sectLPseudofunctor B C).mapComp m n =
      Bicategory.Prod.sectLStrongTransComp m n :=
  Bicategory.Prod.sectLPseudofunctor_mapComp B C m n

example {b c d : B} (m : b ⟶ c) (n : c ⟶ d) :
    (Bicategory.Prod.sectRPseudofunctor B C).mapComp m n =
      Bicategory.Prod.sectRStrongTransComp m n :=
  Bicategory.Prod.sectRPseudofunctor_mapComp B C m n

example (c : C) :
    Bicategory.Prod.sectLStrongTrans (B := B) (𝟙 c) ≅
      𝟙 (Bicategory.Prod.sectL B c).toPseudofunctor :=
  Bicategory.Prod.sectLStrongTransId c

example (b : B) :
    Bicategory.Prod.sectRStrongTrans (C := C) (𝟙 b) ≅
      𝟙 (Bicategory.Prod.sectR b C).toPseudofunctor :=
  Bicategory.Prod.sectRStrongTransId b

example (c : C) (x : B) :
    (Bicategory.Prod.sectLStrongTransId c).hom.as.app x = (𝟙 (𝟙 x), 𝟙 (𝟙 c)) :=
  Bicategory.Prod.sectLStrongTransId_hom_app c x

example (c : C) (x : B) :
    (Bicategory.Prod.sectLStrongTransId c).inv.as.app x = (𝟙 (𝟙 x), 𝟙 (𝟙 c)) :=
  Bicategory.Prod.sectLStrongTransId_inv_app c x

example (b : B) (y : C) :
    (Bicategory.Prod.sectRStrongTransId b).hom.as.app y = (𝟙 (𝟙 b), 𝟙 (𝟙 y)) :=
  Bicategory.Prod.sectRStrongTransId_hom_app b y

example (b : B) (y : C) :
    (Bicategory.Prod.sectRStrongTransId b).inv.as.app y = (𝟙 (𝟙 b), 𝟙 (𝟙 y)) :=
  Bicategory.Prod.sectRStrongTransId_inv_app b y

example (c : C) :
    (Bicategory.Prod.sectLPseudofunctor B C).mapId c =
      Bicategory.Prod.sectLStrongTransId c :=
  Bicategory.Prod.sectLPseudofunctor_mapId B C c

example (b : B) :
    (Bicategory.Prod.sectRPseudofunctor B C).mapId b =
      Bicategory.Prod.sectRStrongTransId b :=
  Bicategory.Prod.sectRPseudofunctor_mapId B C b

end FixedAxis

section SectionEquations

example (K : A ⥤ᵖ B) (c : C) :
    (Bicategory.Prod.sectL A c).toPseudofunctor.comp (K.prodMap (Pseudofunctor.id C)) =
      K.comp (Bicategory.Prod.sectL B c).toPseudofunctor :=
  Pseudofunctor.sectL_comp_prodMap K c

example (a : A) (K : B ⥤ᵖ C) :
    (Bicategory.Prod.sectR a B).toPseudofunctor.comp ((Pseudofunctor.id A).prodMap K) =
      K.comp (Bicategory.Prod.sectR a C).toPseudofunctor :=
  Pseudofunctor.sectR_comp_prodMap a K

example (a : A) :
    (Bicategory.Prod.sectR a (B × C)).toPseudofunctor.comp (Pseudofunctor.unassoc A B C) =
      (Bicategory.Prod.sectR a B).toPseudofunctor.prodMap (Pseudofunctor.id C) :=
  Pseudofunctor.sectR_comp_unassoc a

example (b : B) :
    ((Pseudofunctor.id A).prodMap (Bicategory.Prod.sectR b C).toPseudofunctor).comp
        (Pseudofunctor.unassoc A B C) =
      (Bicategory.Prod.sectL A b).toPseudofunctor.prodMap (Pseudofunctor.id C) :=
  Pseudofunctor.middleSection_comp_unassoc b

example (c : C) :
    ((Pseudofunctor.id A).prodMap (Bicategory.Prod.sectL B c).toPseudofunctor).comp
        (Pseudofunctor.unassoc A B C) =
      (Bicategory.Prod.sectL (A × B) c).toPseudofunctor :=
  Pseudofunctor.lastSection_comp_unassoc c

example (a : A) (b : B) :
    ((Bicategory.Prod.sectR b C).toPseudofunctor.comp
        (Bicategory.Prod.sectR a (B × C)).toPseudofunctor).comp
        (Pseudofunctor.unassoc A B C) =
      (Bicategory.Prod.sectR (a, b) C).toPseudofunctor :=
  Pseudofunctor.nestedSectR_comp_unassoc a b

example (b : B) (c : C) :
    (Bicategory.Prod.sectL A b).toPseudofunctor.comp
        ((Pseudofunctor.id A).prodMap (Bicategory.Prod.sectL B c).toPseudofunctor) =
      (Bicategory.Prod.sectL A (b, c)).toPseudofunctor :=
  Pseudofunctor.nestedSectL_comp_prodMap b c

end SectionEquations

section Pairing

example (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) : A ⥤ᵖ (B × C) := Pseudofunctor.pair F G

example (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) (a : A) :
    (Pseudofunctor.pair F G).obj a = (F.obj a, G.obj a) := rfl

example (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) {a b : A} (f : a ⟶ b) :
    (Pseudofunctor.pair F G).map f = (F.map f, G.map f) := rfl

example (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) {a b : A} {f g : a ⟶ b} (σ : f ⟶ g) :
    (Pseudofunctor.pair F G).map₂ σ = (F.map₂ σ, G.map₂ σ) := rfl

example (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) (a : A) :
    (Pseudofunctor.pair F G).mapId a = Iso.prod (F.mapId a) (G.mapId a) := rfl

example (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (Pseudofunctor.pair F G).mapComp f g = Iso.prod (F.mapComp f g) (G.mapComp f g) := rfl

example (H : D ⥤ᵖ A) (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) :
    H.comp (Pseudofunctor.pair F G) = Pseudofunctor.pair (H.comp F) (H.comp G) :=
  Pseudofunctor.comp_pair H F G

example (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) :
    (Pseudofunctor.pair F G).comp (Bicategory.Prod.swap B C).toPseudofunctor =
      Pseudofunctor.pair G F :=
  Pseudofunctor.pair_swap F G

example (P : A ⥤ᵖ B) (Q : A ⥤ᵖ C) (F : B ⥤ᵖ D) (G : C ⥤ᵖ E) :
    (Pseudofunctor.pair P Q).comp (Pseudofunctor.prodMap F G) =
      Pseudofunctor.pair (P.comp F) (Q.comp G) :=
  Pseudofunctor.pair_prodMap P Q F G

example : ((A × B) × C) ⥤ᵖ (A × (B × C)) := Pseudofunctor.assoc A B C

example (a : (A × B) × C) :
    (Pseudofunctor.assoc A B C).obj a = (a.1.1, a.1.2, a.2) := rfl

example {a b : (A × B) × C} (f : a ⟶ b) :
    (Pseudofunctor.assoc A B C).map f = (f.1.1, f.1.2, f.2) := rfl

example {a b : (A × B) × C} {f g : a ⟶ b} (σ : f ⟶ g) :
    (Pseudofunctor.assoc A B C).map₂ σ = (σ.1.1, σ.1.2, σ.2) := rfl

example (a : (A × B) × C) :
    (Pseudofunctor.assoc A B C).mapId a = Iso.refl (𝟙 (a.1.1, a.1.2, a.2)) := rfl

example {a b c : (A × B) × C} (f : a ⟶ b) (g : b ⟶ c) :
    (Pseudofunctor.assoc A B C).mapComp f g =
      Iso.refl (f.1.1 ≫ g.1.1, f.1.2 ≫ g.1.2, f.2 ≫ g.2) := rfl

example :
    (Pseudofunctor.assoc A B C).comp (Pseudofunctor.unassoc A B C) =
      Pseudofunctor.id ((A × B) × C) :=
  Pseudofunctor.assoc_unassoc

example :
    (Pseudofunctor.unassoc A B C).comp (Pseudofunctor.assoc A B C) =
      Pseudofunctor.id (A × (B × C)) :=
  Pseudofunctor.unassoc_assoc

example (F : A ⥤ᵖ B) (G : A ⥤ᵖ C) (H : A ⥤ᵖ D) :
    (Pseudofunctor.pair (Pseudofunctor.pair F G) H).comp (Pseudofunctor.assoc B C D) =
      Pseudofunctor.pair F (Pseudofunctor.pair G H) :=
  Pseudofunctor.pair_assoc F G H

example :
    (Bicategory.Prod.swap B A).toPseudofunctor =
      Pseudofunctor.pair (Bicategory.Prod.snd B A).toPseudofunctor
        (Bicategory.Prod.fst B A).toPseudofunctor :=
  Pseudofunctor.ProjectionRecords.swap_eq

example (F : A ⥤ᵖ C) (G : B ⥤ᵖ D) :
    (Bicategory.Prod.swap B A).toPseudofunctor.comp (Pseudofunctor.prodMap F G) =
      Pseudofunctor.pair ((Bicategory.Prod.snd B A).toPseudofunctor.comp F)
        ((Bicategory.Prod.fst B A).toPseudofunctor.comp G) :=
  Pseudofunctor.ProjectionRecords.swap_prodMap_eq F G

end Pairing

section PairedTransformations

variable {F F' : A ⥤ᵖ B} {G G' : A ⥤ᵖ C}
  {η η' : F ⟶ F'} {θ θ' : G ⟶ G'}

example (η : F ⟶ F') (θ : G ⟶ G') :
    Pseudofunctor.pair F G ⟶ Pseudofunctor.pair F' G' :=
  Pseudofunctor.StrongTrans.pair η θ

example (η : F ⟶ F') (θ : G ⟶ G') (a : A) :
    (Pseudofunctor.StrongTrans.pair η θ).app a = (η.app a, θ.app a) :=
  Pseudofunctor.StrongTrans.pair_app η θ a

example (η : F ⟶ F') (θ : G ⟶ G') {a b : A} (f : a ⟶ b) :
    (Pseudofunctor.StrongTrans.pair η θ).naturality f =
      (η.naturality f).prod (θ.naturality f) := rfl

example (i : η ≅ η') (j : θ ≅ θ') :
    Pseudofunctor.StrongTrans.pair η θ ≅ Pseudofunctor.StrongTrans.pair η' θ' :=
  Pseudofunctor.StrongTrans.pairIso i j

example (i : η ≅ η') (j : θ ≅ θ') (a : A) :
    (Pseudofunctor.StrongTrans.pairIso i j).hom.as.app a =
      (i.hom.as.app a, j.hom.as.app a) :=
  Pseudofunctor.StrongTrans.pairIso_hom_app i j a

example (i : η ≅ η') (j : θ ≅ θ') (a : A) :
    (Pseudofunctor.StrongTrans.pairIso i j).inv.as.app a =
      (i.inv.as.app a, j.inv.as.app a) :=
  Pseudofunctor.StrongTrans.pairIso_inv_app i j a

end PairedTransformations

section ProductTransformations

variable {F F' : A ⥤ᵖ B} {G G' : C ⥤ᵖ D}
  {η η' : F ⟶ F'} {θ θ' : G ⟶ G'}

example (i : η ≅ η') (j : θ ≅ θ') :
    Pseudofunctor.StrongTrans.prod η θ ≅ Pseudofunctor.StrongTrans.prod η' θ' :=
  Pseudofunctor.StrongTrans.prodIso i j

example (i : η ≅ η') (j : θ ≅ θ') (a : A × C) :
    (Pseudofunctor.StrongTrans.prodIso i j).hom.as.app a =
      (i.hom.as.app a.1, j.hom.as.app a.2) :=
  Pseudofunctor.StrongTrans.prodIso_hom_app i j a

example (i : η ≅ η') (j : θ ≅ θ') (a : A × C) :
    (Pseudofunctor.StrongTrans.prodIso i j).inv.as.app a =
      (i.inv.as.app a.1, j.inv.as.app a.2) :=
  Pseudofunctor.StrongTrans.prodIso_inv_app i j a

end ProductTransformations

#print axioms Bicategory.Prod.sectLPseudofunctor
#print axioms Bicategory.Prod.sectRPseudofunctor
#print axioms Bicategory.Prod.sectLStrongTransComp
#print axioms Bicategory.Prod.sectRStrongTransComp
#print axioms Pseudofunctor.sectL_comp_prodMap
#print axioms Pseudofunctor.sectR_comp_prodMap
#print axioms Pseudofunctor.nestedSectR_comp_unassoc
#print axioms Pseudofunctor.nestedSectL_comp_prodMap
#print axioms Pseudofunctor.pair
#print axioms Pseudofunctor.pair_assoc
#print axioms Pseudofunctor.StrongTrans.pairIso
#print axioms Pseudofunctor.StrongTrans.prodIso

end CategoryTheory
