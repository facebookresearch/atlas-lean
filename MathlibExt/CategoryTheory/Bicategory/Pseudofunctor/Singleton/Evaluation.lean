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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Singleton.Equivalence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.StrongTrans
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Functor.FullyFaithful

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Complete comparisons are retained by singleton-source evaluation

Evaluation is fully faithful on modifications when the source object and
one-cell types are singletons. Complete strong transformations and adjoint
equivalences are determined by their original component data.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.SingletonSource

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe wT vT uT wC vC uC

variable {T : Type uT} [Bicategory.{wT, vT} T] [Subsingleton T]
  [∀ a b : T, Subsingleton (a ⟶ b)]
  [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)]
  (t : T) {C : Type uC} [Bicategory.{wC, vC} C]

omit [Subsingleton T]
  [∀ (a b : T), Subsingleton (a ⟶ b)]
  [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- The actual native modification category, pinned at the terminal source universe. -/
local instance unitStrongTransHomCategory (P Q : T ⥤ᵖ C) :
    Category.{max uT wC} (Pseudofunctor.StrongTrans P Q) :=
  @Pseudofunctor.StrongTrans.homCategory T
    (inferInstance : Bicategory T) C (inferInstance : Bicategory.{wC, vC} C) P Q

omit [Subsingleton T]
  [∀ (a b : T), Subsingleton (a ⟶ b)]
  [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- The forced unit-arrow naturality retains both actual mapId comparisons. -/
private def forcedNaturality (P Q : T ⥤ᵖ C) (h : P.obj t ⟶ Q.obj t) :
    P.map (𝟙 t) ≫ h ≅ h ≫ Q.map (𝟙 t) :=
  whiskerRightIso (P.mapId t) h ≪≫ λ_ h ≪≫ (ρ_ h).symm ≪≫
    whiskerLeftIso h (Q.mapId t).symm

omit [Subsingleton T]
  [∀ (a b : T), Subsingleton (a ⟶ b)]
  [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
private theorem forcedNaturality_heq (P Q : T ⥤ᵖ C)
    {h k : P.obj t ⟶ Q.obj t} (hk : h = k) :
    HEq (forcedNaturality t P Q h) (forcedNaturality t P Q k) := by
  cases hk
  rfl

omit [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- Terminal evaluation retains the entire strong transformation, not only its one-cell. -/
theorem strongTrans_ext_component {P Q : T ⥤ᵖ C} (eta theta : P ⟶ Q)
    (h : eta.app t = theta.app t) : eta = theta := by
  refine Pseudofunctor.StrongTrans.ext (fun a => ?_) ?_
  · have ha : a = t := Subsingleton.elim _ _
    subst a
    exact h
  · intro a b f
    have ha : a = t := Subsingleton.elim _ _
    subst a
    have hb : b = t := Subsingleton.elim _ _
    subst b
    have hf : f = 𝟙 t := Subsingleton.elim _ _
    subst f
    exact (heq_of_eq (by
      simpa only [forcedNaturality] using
        Pseudofunctor.StrongTrans.naturality_id_iso eta t)).trans
      ((forcedNaturality_heq t P Q h).trans
        (heq_of_eq (by
          simpa only [forcedNaturality] using
            Pseudofunctor.StrongTrans.naturality_id_iso theta t)).symm)

omit [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- Any actual component three-cell lifts to a complete unit-domain modification. -/
def modificationOfComponent {P Q : T ⥤ᵖ C} {eta theta : P ⟶ Q}
    (Gamma : eta.app t ⟶ theta.app t) : eta ⟶ theta :=
  ⟨{ app a := by
      have ha : a = t := Subsingleton.elim _ _
      subst a
      exact Gamma
     naturality {a b} f := by
      have ha : a = t := Subsingleton.elim _ _
      subst a
      have hb : b = t := Subsingleton.elim _ _
      subst b
      have hf : f = 𝟙 t := Subsingleton.elim _ _
      subst f
      rw [Pseudofunctor.StrongTrans.naturality_id_iso eta t,
        Pseudofunctor.StrongTrans.naturality_id_iso theta t]
      simp only [Iso.trans_hom, Iso.symm_hom,
        Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
        Category.assoc]
      rw [Bicategory.whisker_exchange_assoc (P.mapId t).hom Gamma,
        Bicategory.leftUnitor_naturality_assoc Gamma,
        Bicategory.rightUnitor_inv_naturality_assoc Gamma,
        ← Bicategory.whisker_exchange Gamma (Q.mapId t).inv] }⟩

omit [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- The actual lifted three-cell evaluates to the original component. -/
theorem modificationOfComponent_app {P Q : T ⥤ᵖ C} {eta theta : P ⟶ Q}
    (Gamma : eta.app t ⟶ theta.app t) :
    (modificationOfComponent t Gamma).as.app t = Gamma := rfl

omit [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- Evaluation is fully faithful on all complete source weak-unit modifications. -/
def evaluationFullyFaithful (P Q : T ⥤ᵖ C) :
    (Pseudofunctor.StrongTrans.appFunctor P Q t).FullyFaithful where
  preimage Gamma := modificationOfComponent t Gamma
  map_preimage Gamma := rfl
  preimage_map M := by
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro a
    have ha : a = t := Subsingleton.elim _ _
    subst a
    rfl

omit [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- A complete component Iso lifts with both inverse equations and full native naturality. -/
def liftComponentIso {P Q : T ⥤ᵖ C} {eta theta : P ⟶ Q}
    (I : eta.app t ≅ theta.app t) : eta ≅ theta :=
  (evaluationFullyFaithful t P Q).preimageIso I

omit [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- The whole lifted Iso maps exactly to the supplied source component Iso. -/
theorem liftComponentIso_map {P Q : T ⥤ᵖ C} {eta theta : P ⟶ Q}
    (I : eta.app t ≅ theta.app t) :
    (Pseudofunctor.StrongTrans.appFunctor P Q t).mapIso (liftComponentIso t I) = I := by
  apply Iso.ext
  exact (evaluationFullyFaithful t P Q).map_preimage I.hom

omit [∀ (a b : T), Subsingleton (a ⟶ b)] [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- Equality of evaluated complete modification Isos implies equality of the original Isos. -/
theorem modIso_ext_component {P Q : T ⥤ᵖ C} {eta theta : P ⟶ Q}
    (U V : eta ≅ theta) (h : Pseudofunctor.modIsoApp U t = Pseudofunctor.modIsoApp V t) :
    U = V := by
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro a
  have ha : a = t := Subsingleton.elim _ _
  subst a
  exact congrArg Iso.hom h

private theorem equivalence_unit_heq_of_eq {X Y : C}
    (E F : Bicategory.Equivalence X Y) (h : E = F) : HEq E.unit F.unit := by
  cases h
  rfl

private theorem equivalence_counit_heq_of_eq {X Y : C}
    (E F : Bicategory.Equivalence X Y) (h : E = F) : HEq E.counit F.counit := by
  cases h
  rfl

omit [∀ (a b : T) (f g : a ⟶ b), Subsingleton (f ⟶ g)] in
/-- All four evaluated adjoint fields determine the entire weak-unit equivalence. -/
theorem equivalence_ext_component {P Q : T ⥤ᵖ C}
    (E F : Bicategory.Equivalence P Q)
    (h : Bicategory.Equivalence.appEquiv E t = Bicategory.Equivalence.appEquiv F t) :
    E = F := by
  have hHom := strongTrans_ext_component t E.hom F.hom (congrArg Bicategory.Equivalence.hom h)
  have hInv := strongTrans_ext_component t E.inv F.inv (congrArg Bicategory.Equivalence.inv h)
  have hUnit := equivalence_unit_heq_of_eq
    (Bicategory.Equivalence.appEquiv E t) (Bicategory.Equivalence.appEquiv F t) h
  have hCounit := equivalence_counit_heq_of_eq
    (Bicategory.Equivalence.appEquiv E t) (Bicategory.Equivalence.appEquiv F t) h
  change HEq (Pseudofunctor.modIsoApp E.unit t) (Pseudofunctor.modIsoApp F.unit t) at hUnit
  change HEq (Pseudofunctor.modIsoApp E.counit t)
    (Pseudofunctor.modIsoApp F.counit t) at hCounit
  cases E with
  | mk eh ei eu ec et =>
    cases F with
    | mk fh fi fu fc ft =>
      dsimp only at hHom hInv hUnit hCounit
      cases hHom
      cases hInv
      have hu : eu = fu := modIso_ext_component t eu fu (eq_of_heq hUnit)
      have hc : ec = fc := modIso_ext_component t ec fc (eq_of_heq hCounit)
      cases hu
      cases hc
      rfl

/-- The complete weak-unit comparison reconstructed from its full evaluated datum
is exactly the original. -/
theorem equivalenceOfComponent_roundtrip {P Q : T ⥤ᵖ C}
    (E : Bicategory.Equivalence P Q) :
    equivalenceOfComponent t P Q (Bicategory.Equivalence.appEquiv E t) = E := by
  apply equivalence_ext_component t
  exact equivalenceOfComponent_appEquiv_point t P Q (Bicategory.Equivalence.appEquiv E t)

end CategoryTheory.Pseudofunctor.SingletonSource
