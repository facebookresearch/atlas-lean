/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.ConnectingBaseChange
public import MathlibExt.Algebra.Homology.MixedComplex.ConnectingBComplex

/-!
# Coefficient transformations of nonsplit connecting squares

A natural transformation of additive coefficient functors acts on the actual
mixed complexes. When both functors are exact, its homology maps commute with
the nonsplit connecting maps and with both orders of the signed Bδ edge.
No coefficient transformation is assumed invertible.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC uD vC vD

namespace MixedComplex.NonsplitConnecting

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- An actual coefficient transformation gives a morphism of the mixed images. -/
def imageTrans (τ : F ⟶ G) : imageFunctor F ⟶ imageFunctor G where
  app M :=
    { underlying := ChainComplex.ofHom (fun n => τ.app (M.underlying.X n))
        (fun n => (τ.naturality (M.underlying.d (n + 1) n)).symm)
      comm_B' n := (τ.naturality (M.B n)).symm }
  naturality f := by
    apply MixedComplex.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    exact τ.naturality (f.underlying.f n)

/-- The coefficient comparison has the original transformation component. -/
@[simp]
theorem imageTrans_app_f (τ : F ⟶ G) (M : MixedComplex C) (n : ℕ) :
    ((imageTrans τ).app M).underlying.f n = τ.app (M.underlying.X n) := rfl

/-- Identity coefficient transformations retain identity mixed maps. -/
@[simp]
theorem imageTrans_id : imageTrans (𝟙 F) = 𝟙 (imageFunctor F) := by
  apply NatTrans.ext
  intro M
  apply MixedComplex.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- Composition of coefficients retains its actual component order. -/
theorem imageTrans_comp (τ : F ⟶ G) (σ : G ⟶ H) :
    imageTrans (τ ≫ σ) = imageTrans τ ≫ imageTrans σ := by
  apply NatTrans.ext
  intro M
  apply MixedComplex.hom_ext
  apply HomologicalComplex.hom_ext
  intro n
  rfl

/-- The actual induced homology map of the coefficient transformation. -/
def imageTransHomology (τ : F ⟶ G) (M : MixedComplex C) (n : ℕ) :
    (imageObj F M).underlying.homology n ⟶ (imageObj G M).underlying.homology n :=
  HomologicalComplex.homologyMap ((imageTrans τ).app M).underlying n

/-- Identity transformations induce the actual identity on homology. -/
@[simp]
theorem imageTransHomology_id (M : MixedComplex C) (n : ℕ) :
    imageTransHomology (𝟙 F) M n = 𝟙 _ := by
  have h : ((imageTrans (𝟙 F)).app M).underlying = 𝟙 (imageObj F M).underlying := by
    apply HomologicalComplex.hom_ext
    intro k
    rfl
  dsimp only [imageTransHomology]
  rw [h, HomologicalComplex.homologyMap_id]

/-- The induced homology maps preserve composition of coefficients. -/
theorem imageTransHomology_comp (τ : F ⟶ G) (σ : G ⟶ H) (M : MixedComplex C) (n : ℕ) :
    imageTransHomology (τ ≫ σ) M n =
      imageTransHomology τ M n ≫ imageTransHomology σ M n := by
  have h : ((imageTrans (τ ≫ σ)).app M).underlying =
      ((imageTrans τ).app M).underlying ≫ ((imageTrans σ).app M).underlying := by
    apply HomologicalComplex.hom_ext
    intro k
    rfl
  dsimp only [imageTransHomology]
  rw [h, HomologicalComplex.homologyMap_comp]

/-- The B map is natural for the actual coefficient transformation. -/
@[reassoc]
theorem imageTransHomology_B (τ : F ⟶ G) (M : MixedComplex C) (n : ℕ) :
    (imageObj F M).homologyB n ≫ imageTransHomology τ M (n + 1) =
      imageTransHomology τ M n ≫ (imageObj G M).homologyB n :=
  ((imageObj F M).homologyB_naturality n ((imageTrans τ).app M)).symm

/-- The actual short-complex map induced by coefficients. -/
def imageSequenceTrans (τ : F ⟶ G) (S : ShortComplex (MixedComplex C)) :
    S.map (imageFunctor F) ⟶ S.map (imageFunctor G) :=
  S.mapNatTrans (imageTrans τ)

@[simp]
theorem imageSequenceTrans_τ₁ (τ : F ⟶ G) (S : ShortComplex (MixedComplex C)) :
    (imageSequenceTrans τ S).τ₁ = (imageTrans τ).app S.X₁ := rfl

@[simp]
theorem imageSequenceTrans_τ₃ (τ : F ⟶ G) (S : ShortComplex (MixedComplex C)) :
    (imageSequenceTrans τ S).τ₃ = (imageTrans τ).app S.X₃ := rfl

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Coefficient transformations commute with the actual nonsplit connecting morphisms. -/
@[reassoc]
theorem connecting_imageTrans (τ : F ⟶ G) (S : ShortComplex (MixedComplex C))
    (hS : (S.map (MixedComplex.underlyingFunctor C)).ShortExact) (n : ℕ) :
    connecting (S.map (imageFunctor F)) (imageShortExact F S hS) n ≫
        imageTransHomology τ S.X₁ n =
      imageTransHomology τ S.X₃ (n + 1) ≫
        connecting (S.map (imageFunctor G)) (imageShortExact G S hS) n :=
  connecting_naturality (S.map (imageFunctor F)) (imageShortExact F S hS)
    (imageShortExact G S hS) (imageSequenceTrans τ S) n

/-- The δ-then-B edge is natural, with its original order in both coefficient worlds. -/
theorem connecting_B_imageTrans (τ : F ⟶ G) (S : ShortComplex (MixedComplex C))
    (hS : (S.map (MixedComplex.underlyingFunctor C)).ShortExact) (n : ℕ) :
    connecting (S.map (imageFunctor F)) (imageShortExact F S hS) n ≫
        (imageObj F S.X₁).homologyB n ≫ imageTransHomology τ S.X₁ (n + 1) =
      imageTransHomology τ S.X₃ (n + 1) ≫
        connecting (S.map (imageFunctor G)) (imageShortExact G S hS) n ≫
        (imageObj G S.X₁).homologyB n := by
  rw [imageTransHomology_B, reassoc_of% (connecting_imageTrans τ S hS n)]

/-- The B-then-δ edge is natural under the same actual coefficient comparison. -/
theorem B_connecting_imageTrans (τ : F ⟶ G) (S : ShortComplex (MixedComplex C))
    (hS : (S.map (MixedComplex.underlyingFunctor C)).ShortExact) (n : ℕ) :
    (imageObj F S.X₃).homologyB (n + 1) ≫
        connecting (S.map (imageFunctor F)) (imageShortExact F S hS) (n + 1) ≫
        imageTransHomology τ S.X₁ (n + 1) =
      imageTransHomology τ S.X₃ (n + 1) ≫ (imageObj G S.X₃).homologyB (n + 1) ≫
        connecting (S.map (imageFunctor G)) (imageShortExact G S hS) (n + 1) := by
  rw [connecting_imageTrans, reassoc_of% (imageTransHomology_B τ S.X₃ (n + 1))]

/-- The entire connecting B-complex square commutes for exact coefficient transformations. -/
theorem connectingBComplexMap_imageTrans (τ : F ⟶ G) (S : ShortComplex (MixedComplex C))
    (hS : (S.map (MixedComplex.underlyingFunctor C)).ShortExact) :
    connectingBComplexMap (S.map (imageFunctor F)) (imageShortExact F S hS) ≫
        negativeHomologyBComplexMap ((imageTrans τ).app S.X₁) =
      successorHomologyBComplexMap ((imageTrans τ).app S.X₃) ≫
        connectingBComplexMap (S.map (imageFunctor G)) (imageShortExact G S hS) :=
  connectingBComplexMap_naturality (imageShortExact F S hS) (imageShortExact G S hS)
    (imageSequenceTrans τ S)

end MixedComplex.NonsplitConnecting
