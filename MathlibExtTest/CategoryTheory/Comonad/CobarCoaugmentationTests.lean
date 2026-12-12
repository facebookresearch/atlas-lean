/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

import MathlibExt.CategoryTheory.Comonad.CobarCoaugmentation

/-!
# Generic direct-comonadic Cobar coaugmentation tests

Compile-time public API consumers for `CobalancedCopairing`: the cobalancing
predicate in both public forms, the coaction-equation constructor, the induced
data map with coface/codegeneracy laws and Cat-valued unop recursion, the
augmented-data and genuine coaugmented projections, and the induced-map
components with naturality and square composition. Uses generic
comonads/comodules at the source generality; claims no totalization,
normalization, adjunction, representability, or derived content.
-/

namespace CategoryTheory
namespace Comonad
namespace CobarCoaugmentationTests

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {A : Type u₃} [Category.{v₃} A]
variable {G : Comonad C}
variable {R R' R'' : RightComodule G D}
variable {L L' L'' : LeftComodule A G}

section CobalancedForms
example {Q : A ⥤ D} (p : Q ⟶ cobarObj G R L 0) :
    IsCobalanced (G := G) (R := R) (L := L) p ↔
      p ≫ cobarCoface (G := G) (R := R) (L := L) 0 0 =
        p ≫ cobarCoface (G := G) (R := R) (L := L) 0 1 :=
  isCobalanced_iff_coface_eq
example {Q : A ⥤ D} (p : Q ⟶ cobarObj G R L 0) :
    IsCobalanced (G := G) (R := R) (L := L) p ↔
      ∀ (a : A),
        p.app a ≫ R.coaction.app (L.functor.obj a) =
        p.app a ≫ R.functor.map (L.coaction.app a) :=
  isCobalanced_iff_coaction_eq
end CobalancedForms

section Constructor
example {Q : A ⥤ D} (p : Q ⟶ cobarObj G R L 0)
    (h : ∀ (a : A),
      p.app a ≫ R.coaction.app (L.functor.obj a) =
      p.app a ≫ R.functor.map (L.coaction.app a)) :
    (CobalancedCopairing.mkOfCoactionEq (G := G) (R := R) (L := L) p h).source =
      Q :=
  CobalancedCopairing.mkOfCoactionEq_source p h
example {Q : A ⥤ D} (p : Q ⟶ cobarObj G R L 0)
    (h : ∀ (a : A),
      p.app a ≫ R.coaction.app (L.functor.obj a) =
      p.app a ≫ R.functor.map (L.coaction.app a)) :
    (CobalancedCopairing.mkOfCoactionEq (G := G) (R := R) (L := L) p h).copairing =
      p :=
  CobalancedCopairing.mkOfCoactionEq_copairing p h
end Constructor

section DataHom
example (b : CobalancedCopairing G R L) :
    (b.toDataHom).app 0 = b.copairing.op :=
  CobalancedCopairing.toDataHom_app_zero b
example (b : CobalancedCopairing G R L) (n : ℕ) :
    (b.toDataHom).app (n + 1) =
      (cobarDataOp G R L).δ (0 : Fin (n + 2)) ≫ (b.toDataHom).app n :=
  CobalancedCopairing.toDataHom_app_succ b n
example (b : CobalancedCopairing G R L) (n : ℕ) (i : Fin (n + 2)) :
    (cobarDataOp G R L).δ i ≫ (b.toDataHom).app n =
      (b.toDataHom).app (n + 1) :=
  CobalancedCopairing.toDataHom_face b n i
example (b : CobalancedCopairing G R L) (n : ℕ) (i : Fin (n + 1)) :
    (cobarDataOp G R L).σ i ≫ (b.toDataHom).app (n + 1) =
      (b.toDataHom).app n :=
  CobalancedCopairing.toDataHom_degen b n i
example (b : CobalancedCopairing G R L) :
    ((b.toDataHom).app 0).unop = b.copairing :=
  CobalancedCopairing.toDataHom_unop_app_zero b
example (b : CobalancedCopairing G R L) (n : ℕ) :
    ((b.toDataHom).app (n + 1)).unop =
      ((b.toDataHom).app n).unop ≫
        cobarCoface (G := G) (R := R) (L := L) n 0 :=
  CobalancedCopairing.toDataHom_unop_app_succ b n
end DataHom

section AugmentedProjections
example (b : CobalancedCopairing G R L) :
    (b.toAugmentedData).left = cobarDataOp G R L :=
  CobalancedCopairing.toAugmentedData_left b
example (b : CobalancedCopairing G R L) :
    (b.toAugmentedData).right = Opposite.op b.source :=
  CobalancedCopairing.toAugmentedData_right b
example (b : CobalancedCopairing G R L) :
    (b.toAugmentedData).hom = b.toDataHom :=
  CobalancedCopairing.toAugmentedData_hom b
example (b : CobalancedCopairing G R L) :
    (CosimplicialObject.Augmented.point.obj (b.toCosimplicialAugmented)) =
      b.source :=
  CobalancedCopairing.toCosimplicialAugmented_point b
example (b : CobalancedCopairing G R L) :
    (CosimplicialObject.Augmented.drop.obj (b.toCosimplicialAugmented)) =
      twoSidedCobar G R L :=
  CobalancedCopairing.toCosimplicialAugmented_drop b
example (b : CobalancedCopairing G R L) (Δ : SimplexCategory) :
    (b.toCosimplicialAugmented).hom.app Δ =
      ((b.toDataHom).app Δ.len).unop :=
  CobalancedCopairing.toCosimplicialAugmented_hom_app b Δ
end AugmentedProjections

section InducedMap
example (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (q : b.source ⟶ b'.source)
    (hq : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing) :
    (CobalancedCopairing.toCosimplicialAugmentedMap b b' fR fL q hq).left = q :=
  CobalancedCopairing.toCosimplicialAugmentedMap_left b b' fR fL q hq
example (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (q : b.source ⟶ b'.source)
    (hq : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing) :
    (CobalancedCopairing.toCosimplicialAugmentedMap b b' fR fL q hq).right =
      twoSidedCobarHom fR fL :=
  CobalancedCopairing.toCosimplicialAugmentedMap_right b b' fR fL q hq
example (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (q : b.source ⟶ b'.source)
    (hq : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing)
    (Δ : SimplexCategory) :
    (CobalancedCopairing.toCosimplicialAugmentedMap b b' fR fL q hq).right.app
        Δ =
      cobarMap fR fL Δ.len :=
  CobalancedCopairing.toCosimplicialAugmentedMap_right_app b b' fR fL q hq Δ
example (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (q : b.source ⟶ b'.source)
    (hq : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing)
    (n : ℕ) :
    q ≫ ((b'.toDataHom).app n).unop =
      ((b.toDataHom).app n).unop ≫ cobarMap fR fL n :=
  CobalancedCopairing.toDataHom_unop_naturality b b' fR fL q hq n
example (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (b'' : CobalancedCopairing G R'' L'')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (gR : R' ⟶ R'') (gL : L' ⟶ L'')
    (q : b.source ⟶ b'.source) (r : b'.source ⟶ b''.source)
    (hq1 : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing)
    (hq2 : b'.copairing ≫ cobarMap gR gL 0 = r ≫ b''.copairing) :
    b.copairing ≫ cobarMap (fR ≫ gR) (fL ≫ gL) 0 =
      (q ≫ r) ≫ b''.copairing :=
  CobalancedCopairing.toAugmentedDataMap_comp_hq b b' b'' fR fL gR gL q r hq1
    hq2
example (b : CobalancedCopairing G R L) :
    CobalancedCopairing.toCosimplicialAugmentedMap b b (𝟙 R) (𝟙 L) (𝟙 b.source)
        (by rw [cobarMap_id, Category.comp_id, Category.id_comp]) =
      𝟙 b.toCosimplicialAugmented :=
  CobalancedCopairing.toCosimplicialAugmentedMap_id b
example (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (b'' : CobalancedCopairing G R'' L'')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (gR : R' ⟶ R'') (gL : L' ⟶ L'')
    (q : b.source ⟶ b'.source) (r : b'.source ⟶ b''.source)
    (hq1 : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing)
    (hq2 : b'.copairing ≫ cobarMap gR gL 0 = r ≫ b''.copairing) :
    CobalancedCopairing.toCosimplicialAugmentedMap b b' fR fL q hq1 ≫
        CobalancedCopairing.toCosimplicialAugmentedMap b' b'' gR gL r hq2 =
      CobalancedCopairing.toCosimplicialAugmentedMap b b'' (fR ≫ gR) (fL ≫ gL)
        (q ≫ r)
        (CobalancedCopairing.toAugmentedDataMap_comp_hq b b' b'' fR fL gR gL q
          r hq1 hq2) :=
  CobalancedCopairing.toCosimplicialAugmentedMap_comp b b' b'' fR fL gR gL q r
    hq1 hq2
end InducedMap

end CobarCoaugmentationTests
end Comonad
end CategoryTheory
