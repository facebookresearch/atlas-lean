/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Natural transformations of additively represented functors

An ordinary additive representation of a functor by $Z$ identifies its values with
$\operatorname{Hom}(Z,-)$. A natural transformation between representations by $Z$ and $W$
therefore determines a unique map $W\to Z$. The additive Coyoneda embedding constructs that
map. Evaluation on the identity gives its concrete value, and composition reverses the order
of the representing maps. No derived representation is part of these data.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- For a preadditive category $C$, an additive-group-valued functor $G$ is represented by $Z$
when its values are additively and naturally equivalent to $\operatorname{Hom}_C(Z,-)$.
The object, morphism and coefficient carrier universes are independent. -/
structure AdditiveHomRepresentation (Z : C) (G : C ⥤ AddCommGrpCat.{w}) where
  /-- The ordinary additive Hom representation at every coefficient object. -/
  equiv : ∀ Q : C, (Z ⟶ Q) ≃+ G.obj Q
  /-- Postcomposition in Hom corresponds to the actual coefficient map of the functor. -/
  naturality : ∀ {Q Q' : C} (f : Q ⟶ Q') (x : Z ⟶ Q),
    equiv Q' (x ≫ f) = G.map f (equiv Q x)

namespace AdditiveHomRepresentation

variable {Z W T : C} {G H J : C ⥤ AddCommGrpCat.{w}}
  (ρ : AdditiveHomRepresentation Z G) (σ : AdditiveHomRepresentation W H)

/-- Inverse ordinary representation commutes with every coefficient morphism. -/
theorem symm_naturality {Q Q' : C} (f : Q ⟶ Q') (x : G.obj Q) :
    (ρ.equiv Q').symm (G.map f x) = (ρ.equiv Q).symm x ≫ f := by
  apply (ρ.equiv Q').injective
  rw [(ρ.equiv Q').apply_symm_apply, ρ.naturality,
    (ρ.equiv Q).apply_symm_apply]

/-- An ordinary additive Hom representation makes the represented functor additive. -/
def additive : G.Additive where
  map_add {Q Q'} f g := by
    apply AddCommGrpCat.ext
    intro x
    obtain ⟨a, rfl⟩ := (ρ.equiv Q).surjective x
    change G.map (f + g) (ρ.equiv Q a) =
      G.map f (ρ.equiv Q a) + G.map g (ρ.equiv Q a)
    rw [← ρ.naturality, Preadditive.comp_add, (ρ.equiv Q').map_add,
      ρ.naturality, ρ.naturality]

/-- Express an actual natural transformation in the ordinary additive Coyoneda coordinates. -/
def coyonedaTransformation (η : G ⟶ H) :
    preadditiveCoyoneda.obj (op Z) ⟶ preadditiveCoyoneda.obj (op W) where
  app Q := AddCommGrpCat.ofHom
    ((σ.equiv Q).symm.toAddMonoidHom.comp
      ((η.app Q).hom.comp (ρ.equiv Q).toAddMonoidHom))
  naturality {Q Q'} f := by
    apply AddCommGrpCat.ext
    intro x
    change (σ.equiv Q').symm (η.app Q' (ρ.equiv Q' (x ≫ f))) =
      (σ.equiv Q).symm (η.app Q (ρ.equiv Q x)) ≫ f
    apply (σ.equiv Q').injective
    rw [(σ.equiv Q').apply_symm_apply, ρ.naturality, σ.naturality,
      (σ.equiv Q).apply_symm_apply]
    exact ConcreteCategory.congr_hom (η.naturality f) (ρ.equiv Q x)

/-- The representing map $W\to Z$ of an actual natural transformation is the native
fully faithful additive-Coyoneda preimage, read in the original category. -/
def representingMap (η : G ⟶ H) : W ⟶ Z :=
  ((preadditiveCoyoneda : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{v}).preimage
    (ρ.coyonedaTransformation σ η)).unop

/-- The representing map computes every component on every ordinary Hom representative. -/
theorem representingMap_apply (η : G ⟶ H) (Q : C) (x : Z ⟶ Q) :
    η.app Q (ρ.equiv Q x) = σ.equiv Q (ρ.representingMap σ η ≫ x) := by
  have h := congrArg
    (fun a : preadditiveCoyoneda.obj (op Z) ⟶ preadditiveCoyoneda.obj (op W) => a.app Q x)
    ((preadditiveCoyoneda : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{v}).map_preimage
      (ρ.coyonedaTransformation σ η))
  change ρ.representingMap σ η ≫ x = (σ.equiv Q).symm (η.app Q (ρ.equiv Q x)) at h
  simpa only [(σ.equiv Q).apply_symm_apply] using (congrArg (σ.equiv Q) h).symm

/-- The representing map is obtained by applying the transformation to the represented identity. -/
theorem representingMap_identity_value (η : G ⟶ H) :
    ρ.representingMap σ η = (σ.equiv Z).symm (η.app Z (ρ.equiv Z (𝟙 Z))) := by
  apply (σ.equiv Z).injective
  rw [(σ.equiv Z).apply_symm_apply]
  simpa only [Category.comp_id] using (ρ.representingMap_apply σ η Z (𝟙 Z)).symm

/-- A map with the ordinary component formula is the unique native representing map. -/
theorem representingMap_unique (η : G ⟶ H) (a : W ⟶ Z)
    (ha : ∀ (Q : C) (x : Z ⟶ Q), η.app Q (ρ.equiv Q x) = σ.equiv Q (a ≫ x)) :
    a = ρ.representingMap σ η := by
  apply (σ.equiv Z).injective
  simpa only [Category.comp_id] using
    (ha Z (𝟙 Z)).symm.trans (ρ.representingMap_apply σ η Z (𝟙 Z))

/-- A source map induces the represented natural transformation by native Hom precomposition. -/
def sourceTransformation (a : W ⟶ Z) : G ⟶ H where
  app Q := AddCommGrpCat.ofHom
    ((σ.equiv Q).toAddMonoidHom.comp
      ((((preadditiveCoyoneda : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{v}).map a.op).app Q).hom.comp
        (ρ.equiv Q).symm.toAddMonoidHom))
  naturality {Q Q'} f := by
    apply AddCommGrpCat.ext
    intro x
    change σ.equiv Q' (a ≫ (ρ.equiv Q').symm (G.map f x)) =
      H.map f (σ.equiv Q (a ≫ (ρ.equiv Q).symm x))
    rw [ρ.symm_naturality, ← Category.assoc, σ.naturality]

/-- The induced natural transformation has the actual source-precomposition value. -/
@[simp]
theorem sourceTransformation_apply (a : W ⟶ Z) (Q : C) (x : G.obj Q) :
    (ρ.sourceTransformation σ a).app Q x = σ.equiv Q (a ≫ (ρ.equiv Q).symm x) := rfl

/-- The source-induced transformation preserves the original Hom representative. -/
@[simp]
theorem sourceTransformation_equiv (a : W ⟶ Z) (Q : C) (x : Z ⟶ Q) :
    (ρ.sourceTransformation σ a).app Q (ρ.equiv Q x) = σ.equiv Q (a ≫ x) := by
  rw [sourceTransformation_apply, (ρ.equiv Q).symm_apply_apply]

/-- Native Yoneda recovers the source map of its induced transformation. -/
@[simp]
theorem representingMap_sourceTransformation (a : W ⟶ Z) :
    ρ.representingMap σ (ρ.sourceTransformation σ a) = a := by
  symm
  exact ρ.representingMap_unique σ _ a (ρ.sourceTransformation_equiv σ a)

/-- Every actual natural transformation is induced by its native representing map. -/
@[simp]
theorem sourceTransformation_representingMap (η : G ⟶ H) :
    ρ.sourceTransformation σ (ρ.representingMap σ η) = η := by
  apply NatTrans.ext
  funext Q
  apply AddCommGrpCat.ext
  intro x
  obtain ⟨a, rfl⟩ := (ρ.equiv Q).surjective x
  exact (ρ.sourceTransformation_equiv σ _ Q a).trans
    (ρ.representingMap_apply σ η Q a).symm

/-- Representing maps are additive in actual natural transformations. -/
theorem representingMap_add (η θ : G ⟶ H) :
    ρ.representingMap σ (η + θ) = ρ.representingMap σ η + ρ.representingMap σ θ := by
  rw [representingMap_identity_value, representingMap_identity_value,
    representingMap_identity_value]
  exact (σ.equiv Z).symm.map_add _ _

/-- The zero natural transformation has zero representing map. -/
@[simp]
theorem representingMap_zero : ρ.representingMap σ (0 : G ⟶ H) = 0 := by
  rw [representingMap_identity_value]
  exact (σ.equiv Z).symm.map_zero

/-- Native representing maps form an additive homomorphism on transformation spaces. -/
def representingMapAddHom : (G ⟶ H) →+ (W ⟶ Z) where
  toFun := ρ.representingMap σ
  map_zero' := ρ.representingMap_zero σ
  map_add' := ρ.representingMap_add σ

/-- Additive Yoneda identifies actual natural transformations with the contravariant source maps. -/
def transformationEquiv : (G ⟶ H) ≃+ (W ⟶ Z) where
  toFun := ρ.representingMap σ
  invFun := ρ.sourceTransformation σ
  left_inv := ρ.sourceTransformation_representingMap σ
  right_inv := ρ.representingMap_sourceTransformation σ
  map_add' := ρ.representingMap_add σ

/-- Identity source maps give the identity represented transformation. -/
@[simp]
theorem sourceTransformation_id : ρ.sourceTransformation ρ (𝟙 Z) = 𝟙 G := by
  apply NatTrans.ext
  funext Q
  apply AddCommGrpCat.ext
  intro x
  change ρ.equiv Q ((𝟙 Z) ≫ (ρ.equiv Q).symm x) = x
  rw [Category.id_comp, (ρ.equiv Q).apply_symm_apply]

/-- The actual identity transformation is represented by the identity of its representing object. -/
@[simp]
theorem representingMap_id : ρ.representingMap ρ (𝟙 G) = 𝟙 Z := by
  rw [← ρ.sourceTransformation_id]
  exact ρ.representingMap_sourceTransformation ρ (𝟙 Z)

/-- Successive source-induced transformations compose in the opposite source-map order. -/
theorem sourceTransformation_comp (τ : AdditiveHomRepresentation T J)
    (a : W ⟶ Z) (b : T ⟶ W) :
    ρ.sourceTransformation σ a ≫ σ.sourceTransformation τ b =
      ρ.sourceTransformation τ (b ≫ a) := by
  apply NatTrans.ext
  funext Q
  apply AddCommGrpCat.ext
  intro x
  change τ.equiv Q (b ≫ (σ.equiv Q).symm
      (σ.equiv Q (a ≫ (ρ.equiv Q).symm x))) =
    τ.equiv Q ((b ≫ a) ≫ (ρ.equiv Q).symm x)
  rw [(σ.equiv Q).symm_apply_apply, Category.assoc]

/-- Native representing maps reverse the order of any two actual natural transformations. -/
theorem representingMap_comp (τ : AdditiveHomRepresentation T J)
    (η : G ⟶ H) (θ : H ⟶ J) :
    ρ.representingMap τ (η ≫ θ) =
      σ.representingMap τ θ ≫ ρ.representingMap σ η := by
  rw [← ρ.sourceTransformation_representingMap σ η,
    ← σ.sourceTransformation_representingMap τ θ, ρ.sourceTransformation_comp σ τ]
  exact ρ.representingMap_sourceTransformation τ _

/-- Negation of a natural transformation negates its native representing map. -/
@[simp]
theorem representingMap_neg (η : G ⟶ H) :
    ρ.representingMap σ (-η) = -ρ.representingMap σ η :=
  map_neg (ρ.representingMapAddHom σ) η

/-- The source construction is additive, through the native additive-Yoneda equivalence. -/
theorem sourceTransformation_add (a b : W ⟶ Z) :
    ρ.sourceTransformation σ (a + b) =
      ρ.sourceTransformation σ a + ρ.sourceTransformation σ b :=
  (ρ.transformationEquiv σ).symm.map_add a b

/-- Zero source maps give zero represented transformations. -/
@[simp]
theorem sourceTransformation_zero : ρ.sourceTransformation σ (0 : W ⟶ Z) = 0 :=
  (ρ.transformationEquiv σ).symm.map_zero

end AdditiveHomRepresentation
end CategoryTheory
