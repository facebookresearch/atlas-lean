/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.LaxMonoidalTransport
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Strong tensor transport under actual coproduct preservation

The degree comparison is the coproduct of the original strong tensor
maps followed by the native coproduct comparison. Additivity supplies
preservation of the finite degree coproducts. This proves invertibility
for strong ambient functors, without an exactness or flatness premise.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Category CategoryTheory.Preadditive HomologicalComplex
open Functor.LaxMonoidal

namespace MixedComplex

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [MonoidalCategory C] [MonoidalCategory D]
  [HasZeroObject C] [HasZeroObject D]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  [(curriedTensor D).Additive] [∀ X : D, ((curriedTensor D).obj X).Additive]
  (F : C ⥤ D) [F.Additive] [F.Monoidal]

/-- The exact finite index of the degree-n native tensor coproduct. -/
abbrev tensorDegreeIndex (n : ℕ) := {i : ℕ × ℕ // i.1 + i.2 = n}

/-- The original C tensor objects in degree n. -/
def tensorDegreeFamily (K L : ChainComplex C ℕ) (n : ℕ) : tensorDegreeIndex n → C :=
  fun i => K.X i.val.1 ⊗ L.X i.val.2

instance tensorDegreeIndexFinite (n : ℕ) : Finite (tensorDegreeIndex n) := by
  exact Finite.of_injective
    (fun i => ((⟨i.val.1, by omega⟩, ⟨i.val.2, by omega⟩) : Fin (n + 1) × Fin (n + 1)))
    (by intro i j h; apply Subtype.ext; simpa using h)

variable (K L : ChainComplex C ℕ)
  [HomologicalComplex.HasTensor K L]
  [HomologicalComplex.HasTensor ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K)
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj L)]

/-- Factorization of the actual degree comparison into the coproduct of
native tensorators and the canonical native coproduct comparison. -/
theorem tensorMapDegree_eq_sigmaComparison (n : ℕ) :
    tensorMapDegree F K L n =
      Sigma.map (fun i : tensorDegreeIndex n => μ F (K.X i.val.1) (L.X i.val.2)) ≫
        sigmaComparison F (tensorDegreeFamily K L n) := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  rw [ι_tensorMapDegree]
  change μ F (K.X p) (L.X q) ≫ F.map (Sigma.ι (tensorDegreeFamily K L n) ⟨(p,q),h⟩) = _
  simp only [Sigma.ι_map_assoc, ι_comp_sigmaComparison]

/-- The degree-n comparison is invertible only after the actual original
tensor coproduct is preserved by the strong ambient functor. -/
theorem isIso_tensorMapDegree (n : ℕ)
    [PreservesColimit (Discrete.functor (tensorDegreeFamily K L n)) F] :
    IsIso (tensorMapDegree F K L n) := by
  rw [tensorMapDegree_eq_sigmaComparison]
  haveI (i : tensorDegreeIndex n) : IsIso (μ F (K.X i.val.1) (L.X i.val.2)) := inferInstance
  infer_instance

/-- Additivity preserves the finite coproduct in each connective tensor degree. -/
theorem isIso_tensorMapDegree_of_additive (n : ℕ) : IsIso (tensorMapDegree F K L n) := by
  haveI : PreservesColimit (Discrete.functor (tensorDegreeFamily K L n)) F := inferInstance
  exact isIso_tensorMapDegree F K L n

section MixedIso

variable (M N : MixedComplex C)
  [HomologicalComplex.HasTensor M.underlying N.underlying]
  [HomologicalComplex.HasTensor (F.mapMixedComplexObj M).underlying (F.mapMixedComplexObj N).underlying]

/-- The native chain comparison is an isomorphism under strong tensorators;
additivity supplies actual finite-coproduct preservation. -/
theorem isIso_tensorMapChain : IsIso (tensorMapChain F M.underlying N.underlying) := by
  haveI (n : ℕ) : IsIso ((tensorMapChain F M.underlying N.underlying).f n) :=
    isIso_tensorMapDegree_of_additive F M.underlying N.underlying n
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The actual mixed tensor comparison is the isomorphism associated to
its native chain isomorphism and its already-earned forward B square. -/
def tensorMapIso :
    tensorObj (F.mapMixedComplexObj M) (F.mapMixedComplexObj N) ≅
      F.mapMixedComplexObj (tensorObj M N) := by
  letI := isIso_tensorMapChain F M N
  exact isoOfUnderlying (asIso (tensorMapChain F M.underlying N.underlying))
    (tensorMapDegree_B F M N)

@[simp] theorem tensorMapIso_hom : (tensorMapIso F M N).hom = tensorMap F M N := by
  apply MixedComplex.hom_ext
  rfl

/-- The inverse comparison is characterized by the actual oplax tensorator
on every original summand. It is derived from the proved strong comparison. -/
@[reassoc] theorem map_ι_tensorMapIso_inv (p q n : ℕ) (h : p + q = n) :
    F.map (HomologicalComplex.ιTensorObj M.underlying N.underlying p q n h) ≫
        (tensorMapIso F M N).inv.underlying.f n =
      Functor.OplaxMonoidal.δ F (M.underlying.X p) (N.underlying.X q) ≫
        HomologicalComplex.ιTensorObj (F.mapMixedComplexObj M).underlying
          (F.mapMixedComplexObj N).underlying p q n h := by
  have hs := ι_tensorMap F M N p q n h
  have hi : (tensorMap F M N).underlying.f n ≫
      (tensorMapIso F M N).inv.underlying.f n = 𝟙 _ := by
    simpa only [tensorMapIso_hom, comp_underlying, HomologicalComplex.comp_f,
      id_underlying, HomologicalComplex.id_f] using
        congrArg (fun f => f.underlying.f n) (tensorMapIso F M N).hom_inv_id
  have hc := congrArg (fun f =>
    Functor.OplaxMonoidal.δ F (M.underlying.X p) (N.underlying.X q) ≫ f ≫
      (tensorMapIso F M N).inv.underlying.f n) hs
  simpa only [Category.assoc, hi, Category.comp_id, Functor.Monoidal.δ_μ_assoc] using hc.symm

end MixedIso

section StrongFunctor

variable [∀ X Y : GradedObject ℕ C, GradedObject.HasTensor X Y]
  [∀ X Y : GradedObject ℕ D, GradedObject.HasTensor X Y]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X)]
  [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X)]
  [∀ X Y Z W : GradedObject ℕ C, GradedObject.HasTensor₄ObjExt X Y Z W]
  [∀ X Y Z W : GradedObject ℕ D, GradedObject.HasTensor₄ObjExt X Y Z W]
  [∀ X Y Z : GradedObject ℕ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℕ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z : GradedObject ℕ D, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℕ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]

/-- The original strong unit and native single-complex comparison give
invertibility of the earned mixed unit map. -/
theorem isIso_mapUnit : IsIso (mapUnit F) := by
  haveI : IsIso (mapUnitChain F) := by
    dsimp [mapUnitChain]
    infer_instance
  exact MixedComplex.isIso_of_underlying _

/-- An additive strong monoidal ambient functor induces a strong mixed
functor through the earned unit and finite tensor comparison isomorphisms. -/
noncomputable instance instMapMixedComplexMonoidal : F.mapMixedComplex.Monoidal := by
  haveI : IsIso (ε F.mapMixedComplex) := by simpa using isIso_mapUnit F
  haveI (M N : MixedComplex C) : IsIso (μ F.mapMixedComplex M N) := by
    rw [mapMixedComplex_μ]
    rw [← tensorMapIso_hom F M N]
    infer_instance
  exact (Functor.CoreMonoidal.ofLaxMonoidal F.mapMixedComplex).toMonoidal

end StrongFunctor

end MixedComplex
