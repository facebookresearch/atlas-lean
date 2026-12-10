/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.HomRepresentation
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedHomComparisonRawZero
public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedHomResolutionPresentation

/-!
# Native Ext source maps of represented transformations

An actual natural transformation between ordinary additive Hom representations determines a
contravariant source map. Applying the native Ext bifunctor to that map gives its Ext
transformation in every degree. The canonical derived-Hom comparison comes from the published
ordinary representation comparison; no derived isomorphism is supplied as input.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

universe u v w

namespace CategoryTheory.AdditiveHomRepresentation

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {Z W T : C} {G H J : C ⥤ AddCommGrpCat.{w}}
  (ρ : AdditiveHomRepresentation Z G) (σ : AdditiveHomRepresentation W H)

/-- For an actual represented transformation, use its native Yoneda source map in Ext degree $n$.
This is the native Ext bifunctor map, with its original coefficient universe. -/
def extTransformation (η : G ⟶ H) (n : ℕ) :
    Abelian.extFunctorObj.{w} Z n ⟶ Abelian.extFunctorObj.{w} W n :=
  (Abelian.extFunctor.{w} n).map (ρ.representingMap σ η).op

/-- The Ext component is native precomposition by the degree-zero representing-map class. -/
@[simp]
theorem extTransformation_apply (η : G ⟶ H) (Q : C) (n : ℕ)
    (x : Abelian.Ext.{w} Z Q n) :
    (ρ.extTransformation σ η n).app Q x =
      (Abelian.Ext.mk₀ (ρ.representingMap σ η)).comp x (zero_add n) := rfl

/-- Identity represented transformations give the identity native Ext transformation. -/
@[simp]
theorem extTransformation_id (n : ℕ) : ρ.extTransformation ρ (𝟙 G) n = 𝟙 _ := by
  unfold extTransformation
  rw [ρ.representingMap_id]
  exact (Abelian.extFunctor.{w} n).map_id _

/-- Composition of actual transformations is composition of their native Ext source maps. -/
theorem extTransformation_comp (τ : AdditiveHomRepresentation T J)
    (η : G ⟶ H) (θ : H ⟶ J) (n : ℕ) :
    ρ.extTransformation τ (η ≫ θ) n =
      ρ.extTransformation σ η n ≫ σ.extTransformation τ θ n := by
  apply NatTrans.ext
  funext Q
  apply AddCommGrpCat.ext
  intro x
  change (Abelian.Ext.mk₀ (ρ.representingMap τ (η ≫ θ))).comp x (zero_add n) =
    (Abelian.Ext.mk₀ (σ.representingMap τ θ)).comp
      ((Abelian.Ext.mk₀ (ρ.representingMap σ η)).comp x (zero_add n)) (zero_add n)
  rw [ρ.representingMap_comp σ τ]
  exact (Abelian.Ext.mk₀_comp_mk₀_assoc _ _ x).symm

/-- Addition of represented transformations gives addition of the induced Ext transformations. -/
theorem extTransformation_add (η θ : G ⟶ H) (n : ℕ) :
    ρ.extTransformation σ (η + θ) n =
      ρ.extTransformation σ η n + ρ.extTransformation σ θ n := by
  apply NatTrans.ext
  funext Q
  apply AddCommGrpCat.ext
  intro x
  change (Abelian.Ext.mk₀ (ρ.representingMap σ (η + θ))).comp x (zero_add n) = _
  rw [ρ.representingMap_add σ, Abelian.Ext.mk₀_add, Abelian.Ext.add_comp]
  rfl

/-- The zero represented transformation induces the zero native Ext map. -/
@[simp]
theorem extTransformation_zero (n : ℕ) : ρ.extTransformation σ (0 : G ⟶ H) n = 0 := by
  apply NatTrans.ext
  funext Q
  apply AddCommGrpCat.ext
  intro x
  rw [extTransformation_apply, ρ.representingMap_zero σ,
    Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
  rfl

/-- A coefficient morphism commutes with every native Ext transformation constructed here. -/
theorem extTransformation_coefficient (η : G ⟶ H) {Q Q' : C} (f : Q ⟶ Q')
    (n : ℕ) (x : Abelian.Ext.{w} Z Q n) :
    (ρ.extTransformation σ η n).app Q'
        (x.comp (Abelian.Ext.mk₀ f) (add_zero n)) =
      ((ρ.extTransformation σ η n).app Q x).comp (Abelian.Ext.mk₀ f) (add_zero n) := by
  exact ConcreteCategory.congr_hom ((ρ.extTransformation σ η n).naturality f) x

/-- A source-induced transformation gives precisely the native Ext map of that source morphism. -/
@[simp]
theorem extTransformation_source (a : W ⟶ Z) (n : ℕ) :
    ρ.extTransformation σ (ρ.sourceTransformation σ a) n =
      (Abelian.extFunctor.{w} n).map a.op := by
  unfold extTransformation
  rw [ρ.representingMap_sourceTransformation σ]

section Derived

variable [EnoughInjectives C] [G.Additive] [H.Additive]

/-- The canonical derived-Hom isomorphism from this ordinary representation, with the selected
Ext universe and coefficient universe retained. -/
def comparisonIso (n : ℕ) : Abelian.extFunctorObj.{w} Z n ≅ G.rightDerived n :=
  Abelian.derivedHomIsoOfHomEquiv Z G ρ.equiv (fun f x => ρ.naturality f x) n

/-- The component additive equivalence of the canonical derived-Hom comparison. -/
def comparison (Q : C) (n : ℕ) :
    Abelian.Ext.{w} Z Q n ≃+ (G.rightDerived n).obj Q :=
  Abelian.derivedHomAddEquivOfHomEquiv Z G ρ.equiv
    (fun f x => ρ.naturality f x) Q n

/-- The additive comparison is the actual component of the canonical natural isomorphism. -/
@[simp]
theorem comparison_apply (Q : C) (n : ℕ) (x : Abelian.Ext.{w} Z Q n) :
    ρ.comparison Q n x = (ρ.comparisonIso n).hom.app Q x := rfl

/-- Coefficient naturality is the published native Ext/derived comparison naturality. -/
theorem comparison_coefficient {Q Q' : C} (f : Q ⟶ Q') (n : ℕ)
    (x : Abelian.Ext.{w} Z Q n) :
    ρ.comparison Q' n (x.comp (Abelian.Ext.mk₀ f) (add_zero n)) =
      (G.rightDerived n).map f (ρ.comparison Q n x) :=
  Abelian.derivedHomAddEquivOfHomEquiv_naturality Z G ρ.equiv
    (fun g x => ρ.naturality g x) f n x

/-- The degree-zero comparison retains the actual native derived unit on ordinary Hom values. -/
theorem comparison_zero_mk₀ (Q : C) (a : Z ⟶ Q) :
    ρ.comparison Q 0 (Abelian.Ext.mk₀ a) =
      G.toRightDerivedZero.app Q (ρ.equiv Q a) :=
  Abelian.derivedHomIsoOfHomEquiv_zero_mk₀ Z G ρ.equiv
    (fun f x => ρ.naturality f x) Q a

/-- A positive native resolution class retains its actual mapped-resolution cycle value. -/
theorem comparison_extMk (Q : C) (n : ℕ)
    (f : Z ⟶ (injectiveResolution Q).cocomplex.X (n + 1))
    (hf : f ≫ (injectiveResolution Q).cocomplex.d (n + 1) (n + 2) = 0)
    (z : Abelian.resolvedPositiveCycles G Q n)
    (hz : z.val = ρ.equiv ((injectiveResolution Q).cocomplex.X (n + 1)) f) :
    ρ.comparison Q (n + 1)
        ((injectiveResolution Q).extMk f (n + 2) rfl hf) =
      Abelian.resolvedPositiveCycleClass G Q n z :=
  Abelian.derivedHomAddEquivOfHomEquiv_extMk Z G ρ.equiv
    (fun g x => ρ.naturality g x) Q n f hf z hz

/-- The comparison on the canonical surjective positive cycle presentation has its raw
class value. -/
theorem comparison_cycle (Q : C) (n : ℕ) (z : Abelian.resolvedPositiveCycles G Q n) :
    ρ.comparison Q (n + 1)
        (Abelian.resolvedPositiveExtCycleMap Z G ρ.equiv
          (fun f x => ρ.naturality f x) Q n z) =
      Abelian.resolvedPositiveCycleClass G Q n z :=
  Abelian.derivedHomAddEquivOfHomEquiv_cycle_projection Z G ρ.equiv
    (fun f x => ρ.naturality f x) Q n z

/-- Actual Ext classes lift through the published positive cycle presentation. -/
theorem positive_class_surjective (Q : C) (n : ℕ) :
    Function.Surjective (Abelian.resolvedPositiveExtCycleMap Z G ρ.equiv
      (fun f x => ρ.naturality f x) Q n) :=
  Abelian.resolvedPositiveExtCycleMap_surjective Z G ρ.equiv
    (fun f x => ρ.naturality f x) Q n

/-- The comparison is determined by its values on all actual positive cycle representatives. -/
theorem comparison_unique (Q : C) (n : ℕ)
    (f : Abelian.Ext.{w} Z Q (n + 1) → (G.rightDerived (n + 1)).obj Q)
    (hf : ∀ z : Abelian.resolvedPositiveCycles G Q n,
      f (Abelian.resolvedPositiveExtCycleMap Z G ρ.equiv
        (fun g x => ρ.naturality g x) Q n z) = Abelian.resolvedPositiveCycleClass G Q n z) :
    f = ρ.comparison Q (n + 1) :=
  Abelian.derivedHomAddEquivOfHomEquiv_unique Z G ρ.equiv
    (fun g x => ρ.naturality g x) Q n f hf

end Derived
end CategoryTheory.AdditiveHomRepresentation
