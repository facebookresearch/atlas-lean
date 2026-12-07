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

public import MathlibExt.CategoryTheory.Bicategory.Strictification.Comparison.QuasiInverse

/-!
# Hom-category receivers for the specified strictification comparisons

A strong comparison gives an ordinary natural isomorphism between its two
whiskered hom functors. The receiver below retains the whole component
isomorphisms and the identity and composition equations with all constraint
legs. Applied to strictification, it uses the chosen evaluation and singleton,
not an identification of the empty word with the singleton identity.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.StrictificationHom.OrdinaryComparisonClient

open Quiver Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe w₀ v₀ u₀ w₁ v₁ u₁ w v u

/-- Ordinary hom-category data, including both complete constraint equations. -/
structure HomReceiver {A : Type u₀} [Bicategory.{w₀, v₀} A]
    {C : Type u₁} [Bicategory.{w₁, v₁} C] {F G : A ⥤ᵖ C}
    (T : StrongTrans F G) where
  homIso (a b : A) :
    F.toPrelaxFunctor.mapFunctor a b ⋙ Bicategory.postcomp (F.obj a) (T.app b) ≅
      G.toPrelaxFunctor.mapFunctor a b ⋙ Bicategory.precomp (G.obj b) (T.app a)
  component (a b : A) (p : a ⟶ b) : (homIso a b).app p = T.naturality p
  identity (a : A) :
    T.naturality (𝟙 a) ≪≫ Bicategory.whiskerLeftIso (T.app a) (G.mapId a) =
      Bicategory.whiskerRightIso (F.mapId a) (T.app a) ≪≫
        λ_ (T.app a) ≪≫ (ρ_ (T.app a)).symm
  composition {a b c : A} (p : a ⟶ b) (q : b ⟶ c) :
    T.naturality (p ≫ q) ≪≫ Bicategory.whiskerLeftIso (T.app a) (G.mapComp p q) =
      Bicategory.whiskerRightIso (F.mapComp p q) (T.app c) ≪≫
        α_ (F.map p) (F.map q) (T.app c) ≪≫
        Bicategory.whiskerLeftIso (F.map p) (T.naturality q) ≪≫
        (α_ (F.map p) (T.app b) (G.map q)).symm ≪≫
        Bicategory.whiskerRightIso (T.naturality p) (G.map q) ≪≫
        α_ (T.app a) (G.map p) (G.map q)

/-- The three native laws supply the receiver; no coherence equation is an input. -/
def receive {A : Type u₀} [Bicategory.{w₀, v₀} A]
    {C : Type u₁} [Bicategory.{w₁, v₁} C] {F G : A ⥤ᵖ C}
    (T : StrongTrans F G) : HomReceiver T where
  homIso a b := StrongTrans.conjNatIso T a b
  component _ _ _ := rfl
  identity a := StrongTrans.naturalityIdIso T a
  composition p q := StrongTrans.naturalityCompIso T p q

variable {B : Type u} [instB : Bicategory.{w, v} B]

/-- The native modification category for transformations written as `StrongTrans`. -/
local instance strongTransCategory {A : Type u₀} [Bicategory.{w₀, v₀} A]
    {C : Type u₁} [Bicategory.{w₁, v₁} C] {F G : A ⥤ᵖ C} :
    Category (StrongTrans F G) :=
  @StrongTrans.homCategory A _ C _ F G

/-- Normalization uses the actual chosen hom functors. -/
def normalizedHomFunctor (a b : B) : HomCategory a b ⥤ HomCategory a b :=
  (@evaluationFunctor B instB a b) ⋙ (@singletonFunctor B instB a b)

/-- Transfer an arbitrary two-cell to normalized words using the chosen unit. -/
def normalizeCell {a b : B} {p q : HomCategory a b} (eta : p ⟶ q) :
    (normalizedHomFunctor a b).obj p ⟶ (normalizedHomFunctor a b).obj q :=
  ((unitIso a b).app p).inv ≫ eta ≫ ((unitIso a b).app q).hom

theorem normalizeCell_eq_map {a b : B} {p q : HomCategory a b} (eta : p ⟶ q) :
    normalizeCell eta = (normalizedHomFunctor a b).map eta := by
  change ((unitIso a b).app p).inv ≫ (eta ≫ ((unitIso a b).app q).hom) =
    (evaluationFunctor a b ⋙ singletonFunctor a b).map eta
  rw [show eta ≫ ((unitIso a b).app q).hom =
    ((unitIso a b).app p).hom ≫ (evaluationFunctor a b ⋙ singletonFunctor a b).map eta from
      (unitIso a b).hom.naturality eta]
  exact Iso.inv_hom_id_assoc ((unitIso a b).app p) _

/-- The cap is an isomorphism between unequal objects, not an equality of words. -/
theorem empty_cap (a : B) :
    (unitIso a a).app (Path.nil : HomCategory a a) = emptyIdentityIso a ∧
      (Path.nil : HomCategory a a) ≠ (singletonFunctor a a).obj (𝟙 a) :=
  ⟨unitIso_nil a, empty_ne_singleton_identity a⟩

abbrev nativeId : B ⥤ᵖ B := @Pseudofunctor.id B instB
abbrev nativeRoundTrip : B ⥤ᵖ B :=
  @Pseudofunctor.comp B instB (Paths B) (@stringBicategory B instB) B instB
    (@singletonPseudofunctor B instB) (@evaluationPseudofunctor B instB)
abbrev epsilon : StrongTrans (nativeRoundTrip (B := B)) (nativeId (B := B)) :=
  @counitStrongTrans B instB
abbrev mu : StrongTrans (nativeId (B := B)) (nativeRoundTrip (B := B)) :=
  @reverseCounitStrongTrans B instB

def counitReceiver : HomReceiver (epsilon (B := B)) := receive epsilon
def reverseCounitReceiver : HomReceiver (mu (B := B)) := receive mu

theorem native_identity (a : B) :
    epsilon.naturality (𝟙 a) ≪≫ Bicategory.whiskerLeftIso (epsilon.app a) (nativeId.mapId a) =
      Bicategory.whiskerRightIso (nativeRoundTrip.mapId a) (epsilon.app a) ≪≫
        λ_ (epsilon.app a) ≪≫ (ρ_ (epsilon.app a)).symm ∧
    mu.naturality (𝟙 a) ≪≫ Bicategory.whiskerLeftIso (mu.app a) (nativeRoundTrip.mapId a) =
      Bicategory.whiskerRightIso (nativeId.mapId a) (mu.app a) ≪≫
        λ_ (mu.app a) ≪≫ (ρ_ (mu.app a)).symm :=
  ⟨(counitReceiver (B := B)).identity a, (reverseCounitReceiver (B := B)).identity a⟩

/-- Compare a composite native arrow with the composite of its two images. -/
def nativeCompositeIso {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    nativeRoundTrip.map (f ≫ g) ≫ epsilon.app c ≅
      epsilon.app a ≫ (nativeId.map f ≫ nativeId.map g) :=
  ((counitReceiver (B := B)).homIso a c).app (f ≫ g) ≪≫
    Bicategory.whiskerLeftIso (epsilon.app a) (nativeId.mapComp f g)

theorem nativeCompositeIso_eq {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    nativeCompositeIso f g =
      Bicategory.whiskerRightIso (nativeRoundTrip.mapComp f g) (epsilon.app c) ≪≫
        α_ (nativeRoundTrip.map f) (nativeRoundTrip.map g) (epsilon.app c) ≪≫
        Bicategory.whiskerLeftIso (nativeRoundTrip.map f) (epsilon.naturality g) ≪≫
        (α_ (nativeRoundTrip.map f) (epsilon.app b) (nativeId.map g)).symm ≪≫
        Bicategory.whiskerRightIso (epsilon.naturality f) (nativeId.map g) ≪≫
        α_ (epsilon.app a) (nativeId.map f) (nativeId.map g) :=
  (counitReceiver (B := B)).composition f g

/-- Both ordinary receivers keep the original three-factor naturality Isos. -/
theorem native_components {a b : B} (f : a ⟶ b) :
    ((counitReceiver (B := B)).homIso a b).app f =
      ρ_ (𝟙 a ≫ f) ≪≫ (counitIso a b).app f ≪≫ (λ_ f).symm ∧
    ((reverseCounitReceiver (B := B)).homIso a b).app f =
      ρ_ f ≪≫ ((counitIso a b).app f).symm ≪≫ (λ_ (𝟙 a ≫ f)).symm :=
  ⟨rfl, rfl⟩

/-- Arbitrary native two-cells, in each comparison direction. -/
theorem native_squares {a b : B} {f g : a ⟶ b} (eta : f ⟶ g) :
    (nativeRoundTrip.map₂ eta) ▷ epsilon.app b ≫ (epsilon.naturality g).hom =
      (epsilon.naturality f).hom ≫ epsilon.app a ◁ nativeId.map₂ eta ∧
    (nativeId.map₂ eta) ▷ mu.app b ≫ (mu.naturality g).hom =
      (mu.naturality f).hom ≫ mu.app a ◁ nativeRoundTrip.map₂ eta :=
  ⟨epsilon.naturality_naturality eta, mu.naturality_naturality eta⟩

/-- Both directions of both loop modifications retain the native right unitor. -/
theorem native_loop_components (a : B) :
    (@counitAdjointUnitIso B instB).hom.as.app a = (ρ_ (𝟙 a)).inv ∧
    (@counitAdjointUnitIso B instB).inv.as.app a = (ρ_ (𝟙 a)).hom ∧
    (@counitAdjointCounitIso B instB).hom.as.app a = (ρ_ (𝟙 a)).hom ∧
    (@counitAdjointCounitIso B instB).inv.as.app a = (ρ_ (𝟙 a)).inv :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem native_triangles :
    let e := @counitAdjointEquivalence B instB
    Bicategory.leftZigzagIso e.unit e.counit = λ_ e.hom ≪≫ (ρ_ e.hom).symm ∧
      Bicategory.rightZigzagIso e.unit e.counit = ρ_ e.inv ≪≫ (λ_ e.inv).symm :=
  ⟨(@counitAdjointEquivalence B instB).left_triangle,
    Bicategory.Equivalence.right_triangle (@counitAdjointEquivalence B instB)⟩

section Words

local instance : Bicategory.{w, max u v} (Paths B) := @stringBicategory B instB

abbrev wordId : (Paths B) ⥤ᵖ (Paths B) :=
  @Pseudofunctor.id (Paths B) (@stringBicategory B instB)
abbrev wordRoundTrip : (Paths B) ⥤ᵖ (Paths B) :=
  @Pseudofunctor.comp (Paths B) (@stringBicategory B instB) B instB
    (Paths B) (@stringBicategory B instB)
    (@evaluationPseudofunctor B instB) (@singletonPseudofunctor B instB)
abbrev upsilon : StrongTrans (wordId (B := B)) (wordRoundTrip (B := B)) :=
  @unitStrongTrans B instB
abbrev nu : StrongTrans (wordRoundTrip (B := B)) (wordId (B := B)) :=
  @inverseUnitStrongTrans B instB

def unitReceiver : HomReceiver (upsilon (B := B)) := receive upsilon
def inverseUnitReceiver : HomReceiver (nu (B := B)) := receive nu

theorem word_identity (a : Paths B) :
    upsilon.naturality (𝟙 a) ≪≫ Bicategory.whiskerLeftIso (upsilon.app a) (wordRoundTrip.mapId a) =
      Bicategory.whiskerRightIso (wordId.mapId a) (upsilon.app a) ≪≫
        λ_ (upsilon.app a) ≪≫ (ρ_ (upsilon.app a)).symm ∧
    nu.naturality (𝟙 a) ≪≫ Bicategory.whiskerLeftIso (nu.app a) (wordId.mapId a) =
      Bicategory.whiskerRightIso (wordRoundTrip.mapId a) (nu.app a) ≪≫
        λ_ (nu.app a) ≪≫ (ρ_ (nu.app a)).symm :=
  ⟨(unitReceiver (B := B)).identity a, (inverseUnitReceiver (B := B)).identity a⟩

/-- Compare concatenated words with the composite of their singleton evaluations. -/
def wordCompositeIso {a b c : Paths B} (p : a ⟶ b) (q : b ⟶ c) :
    wordId.map (p ≫ q) ≫ upsilon.app c ≅
      upsilon.app a ≫ (wordRoundTrip.map p ≫ wordRoundTrip.map q) :=
  ((unitReceiver (B := B)).homIso a c).app (p ≫ q) ≪≫
    Bicategory.whiskerLeftIso (upsilon.app a) (wordRoundTrip.mapComp p q)

theorem wordCompositeIso_eq {a b c : Paths B} (p : a ⟶ b) (q : b ⟶ c) :
    wordCompositeIso p q =
      Bicategory.whiskerRightIso (wordId.mapComp p q) (upsilon.app c) ≪≫
        α_ (wordId.map p) (wordId.map q) (upsilon.app c) ≪≫
        Bicategory.whiskerLeftIso (wordId.map p) (upsilon.naturality q) ≪≫
        (α_ (wordId.map p) (upsilon.app b) (wordRoundTrip.map q)).symm ≪≫
        Bicategory.whiskerRightIso (upsilon.naturality p) (wordRoundTrip.map q) ≪≫
        α_ (upsilon.app a) (wordRoundTrip.map p) (wordRoundTrip.map q) :=
  (unitReceiver (B := B)).composition p q

/-- Word components remain empty in both directions. -/
theorem word_object_components (a : B) :
    upsilon.app (a : Paths B) = (Path.nil : @HomCategory B instB a a) ∧
      nu.app (a : Paths B) = (Path.nil : @HomCategory B instB a a) := ⟨rfl, rfl⟩

theorem word_components (a b : B) (p : @HomCategory B instB a b) :
    letI : Category.{w} (@Quiver.Hom (Paths B)
        (@stringBicategory B instB).toCategoryStruct.toQuiver a b) :=
      (@stringBicategory B instB).homCategory a b
    ((unitReceiver (B := B)).homIso (a : Paths B) (b : Paths B)).app p =
      (@concatRightUnitorNatIso B instB a b).app p ≪≫ (@unitIso B instB a b).app p ≪≫
        ((@concatLeftUnitorNatIso B instB a b).app
          ((@singletonFunctor B instB a b).obj (@pathEval B instB a b p))).symm ∧
    ((inverseUnitReceiver (B := B)).homIso (a : Paths B) (b : Paths B)).app p =
      (@concatRightUnitorNatIso B instB a b).app
          ((@singletonFunctor B instB a b).obj (@pathEval B instB a b p)) ≪≫
        ((@unitIso B instB a b).app p).symm ≪≫
        ((@concatLeftUnitorNatIso B instB a b).app p).symm := ⟨rfl, rfl⟩

theorem word_squares {a b : Paths B} {p q : a ⟶ b} (eta : p ⟶ q) :
    wordId.map₂ eta ▷ upsilon.app b ≫ (upsilon.naturality q).hom =
      (upsilon.naturality p).hom ≫ upsilon.app a ◁ wordRoundTrip.map₂ eta ∧
    wordRoundTrip.map₂ eta ▷ nu.app b ≫ (nu.naturality q).hom =
      (nu.naturality p).hom ≫ nu.app a ◁ wordId.map₂ eta :=
  ⟨upsilon.naturality_naturality eta, nu.naturality_naturality eta⟩

/-- The original whole loop Isos are used, including their inverse components. -/
theorem word_loop_components (a : B) :
    (@unitLoopIso B instB).hom.as.app (a : Paths B) =
      ((@concatRightUnitorNatIso B instB a a).app Path.nil).inv ∧
    (@unitLoopIso B instB).inv.as.app (a : Paths B) =
      ((@concatRightUnitorNatIso B instB a a).app Path.nil).hom ∧
    (@counitLoopIso B instB).hom.as.app (a : Paths B) =
      ((@concatRightUnitorNatIso B instB a a).app Path.nil).hom ∧
    (@counitLoopIso B instB).inv.as.app (a : Paths B) =
      ((@concatRightUnitorNatIso B instB a a).app Path.nil).inv := ⟨rfl, rfl, rfl, rfl⟩

theorem word_triangles :
    let e := @unitAdjointEquivalence B instB
    Bicategory.leftZigzagIso e.unit e.counit = λ_ e.hom ≪≫ (ρ_ e.hom).symm ∧
      Bicategory.rightZigzagIso e.unit e.counit = ρ_ e.inv ≪≫ (λ_ e.inv).symm :=
  ⟨(@unitAdjointEquivalence B instB).left_triangle,
    Bicategory.Equivalence.right_triangle (@unitAdjointEquivalence B instB)⟩

/-- The receiver retains the three chosen projections of the specified quasi-inverse. -/
theorem specified_inverse_data :
    (@evaluationQuasiInverse B instB).inverse = @singletonPseudofunctor B instB ∧
    (@evaluationQuasiInverse B instB).unitEquiv = (@unitAdjointEquivalence B instB).symm ∧
    (@evaluationQuasiInverse B instB).counitEquiv = @counitAdjointEquivalence B instB :=
  ⟨rfl, rfl, rfl⟩

end Words

end CategoryTheory.Bicategory.StrictificationHom.OrdinaryComparisonClient
