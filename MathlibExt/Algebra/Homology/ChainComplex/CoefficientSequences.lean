/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor
public import MathlibExt.Algebra.Homology.HomologySequenceFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Tensor coefficients in a degreewise split homology sequence

Fix a short complex of chain complexes and a splitting in each degree. Tensoring with any
module preserves those splittings, so it gives a short exact sequence of tensor complexes.
The native homology-sequence functor then supplies the exact six-term windows and a connecting
natural transformation in the coefficient module.

The split family is fixed before coefficients are chosen. The construction does not assert
that an arbitrary tensor functor preserves every short exact sequence, or identify tensor
products of homology with homology of tensor products.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w

namespace ChainComplex

variable (R : Type u) [CommRing R]
  (S : ShortComplex (ChainComplex (ModuleCat.{w} R) ℕ))

/-- The tensor short complex, naturally in its coefficient module. -/
@[implicit_reducible]
def coefficientShortComplexFunctor :
    ModuleCat.{v} R ⥤ ShortComplex (ChainComplex (ModuleCat.{max v w} R) ℕ) where
  obj M := S.map (((ModuleCat.tensorBifunctorAt R).obj M).mapHomologicalComplex
    (ComplexShape.down ℕ))
  map f := S.mapNatTrans
    (((ModuleCat.tensorBifunctorAt R).map f).mapHomologicalComplex (ComplexShape.down ℕ))
  map_id M := by
    rw [Functor.map_id, NatTrans.mapHomologicalComplex_id]
    rfl
  map_comp f g := by
    rw [Functor.map_comp, NatTrans.mapHomologicalComplex_comp]
    rfl

@[simp]
theorem coefficientShortComplexFunctor_obj_X₁ (M : ModuleCat.{v} R) :
    ((coefficientShortComplexFunctor R S).obj M).X₁ =
      (((ModuleCat.tensorBifunctorAt R).obj M).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj S.X₁ :=
  rfl

@[simp]
theorem coefficientShortComplexFunctor_obj_X₂ (M : ModuleCat.{v} R) :
    ((coefficientShortComplexFunctor R S).obj M).X₂ =
      (((ModuleCat.tensorBifunctorAt R).obj M).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj S.X₂ :=
  rfl

@[simp]
theorem coefficientShortComplexFunctor_obj_X₃ (M : ModuleCat.{v} R) :
    ((coefficientShortComplexFunctor R S).obj M).X₃ =
      (((ModuleCat.tensorBifunctorAt R).obj M).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj S.X₃ :=
  rfl

/-- Coefficient change on the first complex retains the actual tensor-factor map. -/
@[simp]
theorem coefficientShortComplexFunctor_map_τ₁_f_tmul {M N : ModuleCat.{v} R}
    (f : M ⟶ N) (n : ℕ) (m : M) (x : S.X₁.X n) :
    ((((coefficientShortComplexFunctor R S).map f).τ₁).f n).hom (m ⊗ₜ[R] x) =
      f.hom m ⊗ₜ[R] x := by
  change TensorProduct.map f.hom (LinearMap.id : S.X₁.X n →ₗ[R] S.X₁.X n)
    (m ⊗ₜ[R] x) = _
  exact TensorProduct.map_tmul _ _ _ _

/-- Coefficient change on the middle complex retains the actual tensor-factor map. -/
@[simp]
theorem coefficientShortComplexFunctor_map_τ₂_f_tmul {M N : ModuleCat.{v} R}
    (f : M ⟶ N) (n : ℕ) (m : M) (x : S.X₂.X n) :
    ((((coefficientShortComplexFunctor R S).map f).τ₂).f n).hom (m ⊗ₜ[R] x) =
      f.hom m ⊗ₜ[R] x := by
  change TensorProduct.map f.hom (LinearMap.id : S.X₂.X n →ₗ[R] S.X₂.X n)
    (m ⊗ₜ[R] x) = _
  exact TensorProduct.map_tmul _ _ _ _

/-- Coefficient change on the third complex retains the actual tensor-factor map. -/
@[simp]
theorem coefficientShortComplexFunctor_map_τ₃_f_tmul {M N : ModuleCat.{v} R}
    (f : M ⟶ N) (n : ℕ) (m : M) (x : S.X₃.X n) :
    ((((coefficientShortComplexFunctor R S).map f).τ₃).f n).hom (m ⊗ₜ[R] x) =
      f.hom m ⊗ₜ[R] x := by
  change TensorProduct.map f.hom (LinearMap.id : S.X₃.X n →ₗ[R] S.X₃.X n)
    (m ⊗ₜ[R] x) = _
  exact TensorProduct.map_tmul _ _ _ _

/-- The specified degreewise splittings earn short exactness after tensoring with any module. -/
theorem coefficientShortComplexFunctor_shortExact
    (σ : ∀ n : ℕ,
      (S.map (HomologicalComplex.eval (ModuleCat.{w} R) (ComplexShape.down ℕ) n)).Splitting)
    (M : ModuleCat.{v} R) :
    ((coefficientShortComplexFunctor R S).obj M).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  intro n
  change ((S.map (HomologicalComplex.eval (ModuleCat.{w} R) (ComplexShape.down ℕ) n)).map
    ((ModuleCat.tensorBifunctorAt R).obj M)).ShortExact
  exact ((σ n).map ((ModuleCat.tensorBifunctorAt R).obj M)).shortExact

/-- The exact six-term window of this fixed split family, naturally in coefficients. -/
@[implicit_reducible]
def coefficientHomologySequenceFunctor
    (σ : ∀ n : ℕ,
      (S.map (HomologicalComplex.eval (ModuleCat.{w} R) (ComplexShape.down ℕ) n)).Splitting)
    (n : ℕ) :
    ModuleCat.{v} R ⥤ ComposableArrows.ExactSequences (ModuleCat.{max v w} R) 5 :=
  HomologicalComplex.HomologySequence.exactSequenceFunctorOfFamily
    (coefficientShortComplexFunctor R S)
      (fun M => coefficientShortComplexFunctor_shortExact R S σ M)
        (n + 1) n (by rfl)

/-- The connecting natural transformation for this fixed split family. Its components are
the native connecting maps of the earned tensor short exact sequences. -/
@[implicit_reducible]
def coefficientConnectingNatTrans
    (σ : ∀ n : ℕ,
      (S.map (HomologicalComplex.eval (ModuleCat.{w} R) (ComplexShape.down ℕ) n)).Splitting)
    (n : ℕ) :
    coefficientShortComplexFunctor R S ⋙ ShortComplex.π₃ ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{max v w} R) (ComplexShape.down ℕ) (n + 1) ⟶
      coefficientShortComplexFunctor R S ⋙ ShortComplex.π₁ ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{max v w} R) (ComplexShape.down ℕ) n :=
  HomologicalComplex.HomologySequence.δNatTransOfFamily
    (coefficientShortComplexFunctor R S)
      (fun M => coefficientShortComplexFunctor_shortExact R S σ M)
        (n + 1) n (by rfl)

@[simp]
theorem coefficientConnectingNatTrans_app
    (σ : ∀ n : ℕ,
      (S.map (HomologicalComplex.eval (ModuleCat.{w} R) (ComplexShape.down ℕ) n)).Splitting)
    (n : ℕ) (M : ModuleCat.{v} R) :
    (coefficientConnectingNatTrans R S σ n).app M =
      (coefficientShortComplexFunctor_shortExact R S σ M).δ (n + 1) n (by rfl) :=
  rfl

/-- The connecting map is the central edge of the actual exact six-term window. -/
theorem coefficientConnectingNatTrans_app_eq_sequence_edge
    (σ : ∀ n : ℕ,
      (S.map (HomologicalComplex.eval (ModuleCat.{w} R) (ComplexShape.down ℕ) n)).Splitting)
    (n : ℕ) (M : ModuleCat.{v} R) :
    (coefficientConnectingNatTrans R S σ n).app M =
      ((coefficientHomologySequenceFunctor R S σ n).obj M).obj.map' 2 3 :=
  rfl

/-- Change of coefficients commutes with the original connecting map of the tensor family. -/
@[reassoc]
theorem coefficientConnectingNatTrans_naturality
    (σ : ∀ n : ℕ,
      (S.map (HomologicalComplex.eval (ModuleCat.{w} R) (ComplexShape.down ℕ) n)).Splitting)
    (n : ℕ) {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    (coefficientConnectingNatTrans R S σ n).app M ≫
        HomologicalComplex.homologyMap ((coefficientShortComplexFunctor R S).map f).τ₁ n =
      HomologicalComplex.homologyMap ((coefficientShortComplexFunctor R S).map f).τ₃ (n + 1) ≫
        (coefficientConnectingNatTrans R S σ n).app N :=
  ((coefficientConnectingNatTrans R S σ n).naturality f).symm

/-- A map of the original short complexes induces a natural map of their tensor families.
No compatibility with a chosen splitting is required. -/
@[implicit_reducible]
def coefficientShortComplexNatTrans
    {T : ShortComplex (ChainComplex (ModuleCat.{w} R) ℕ)} (φ : S ⟶ T) :
    coefficientShortComplexFunctor R S ⟶ coefficientShortComplexFunctor R T where
  app M := (((ModuleCat.tensorBifunctorAt R).obj M).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapShortComplex.map φ
  naturality M N f := by
    apply ShortComplex.hom_ext
    · exact ((((ModuleCat.tensorBifunctorAt R).map f).mapHomologicalComplex
        (ComplexShape.down ℕ)).naturality φ.τ₁).symm
    · exact ((((ModuleCat.tensorBifunctorAt R).map f).mapHomologicalComplex
        (ComplexShape.down ℕ)).naturality φ.τ₂).symm
    · exact ((((ModuleCat.tensorBifunctorAt R).map f).mapHomologicalComplex
        (ComplexShape.down ℕ)).naturality φ.τ₃).symm

@[simp]
theorem coefficientShortComplexNatTrans_id :
    coefficientShortComplexNatTrans R S (𝟙 S) = 𝟙 (coefficientShortComplexFunctor R S) := by
  apply NatTrans.ext
  funext M
  exact (((ModuleCat.tensorBifunctorAt R).obj M).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapShortComplex.map_id S

@[simp]
theorem coefficientShortComplexNatTrans_comp
    {T U : ShortComplex (ChainComplex (ModuleCat.{w} R) ℕ)} (φ : S ⟶ T) (ψ : T ⟶ U) :
    coefficientShortComplexNatTrans R S (φ ≫ ψ) =
      coefficientShortComplexNatTrans R S φ ≫ coefficientShortComplexNatTrans R T ψ := by
  apply NatTrans.ext
  funext M
  exact (((ModuleCat.tensorBifunctorAt R).obj M).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapShortComplex.map_comp φ ψ

/-- The third tensor-family component is the actual mapped original third chain component. -/
@[simp]
theorem coefficientShortComplexNatTrans_app_τ₃_f_tmul
    {T : ShortComplex (ChainComplex (ModuleCat.{w} R) ℕ)} (φ : S ⟶ T)
    (M : ModuleCat.{v} R) (n : ℕ) (m : M) (x : S.X₃.X n) :
    (((coefficientShortComplexNatTrans R S φ).app M).τ₃.f n).hom (m ⊗ₜ[R] x) =
      m ⊗ₜ[R] (φ.τ₃.f n).hom x := by
  change TensorProduct.map (LinearMap.id : M →ₗ[R] M) (φ.τ₃.f n).hom (m ⊗ₜ[R] x) = _
  exact TensorProduct.map_tmul _ _ _ _

/-- The connecting map is natural in the specified split family as well as in its coefficients. -/
@[reassoc]
theorem coefficientConnectingNatTrans_naturality_shortComplex
    (σ : ∀ n : ℕ,
      (S.map (HomologicalComplex.eval (ModuleCat.{w} R) (ComplexShape.down ℕ) n)).Splitting)
    {T : ShortComplex (ChainComplex (ModuleCat.{w} R) ℕ)}
    (τ : ∀ n : ℕ,
      (T.map (HomologicalComplex.eval (ModuleCat.{w} R) (ComplexShape.down ℕ) n)).Splitting)
    (φ : S ⟶ T) (M : ModuleCat.{v} R) (n : ℕ) :
    (coefficientConnectingNatTrans R S σ n).app M ≫
        HomologicalComplex.homologyMap ((coefficientShortComplexNatTrans R S φ).app M).τ₁ n =
      HomologicalComplex.homologyMap ((coefficientShortComplexNatTrans R S φ).app M).τ₃ (n + 1) ≫
        (coefficientConnectingNatTrans R T τ n).app M :=
  HomologicalComplex.HomologySequence.δ_naturality
    ((coefficientShortComplexNatTrans R S φ).app M)
      (coefficientShortComplexFunctor_shortExact R S σ M)
        (coefficientShortComplexFunctor_shortExact R T τ M) (n + 1) n (by rfl)

end ChainComplex
