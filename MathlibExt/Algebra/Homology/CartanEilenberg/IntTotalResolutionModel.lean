/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

/-
The total-object lifting proof uses the coproduct projectivity argument from
Mathlib/CategoryTheory/Preadditive/Projective/Basic.lean.
Copyright (c) 2020 Markus Himmel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel, Kim Morrison
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntTotalAugmentationQuasiIso
public import MathlibExt.Algebra.Homology.ChainToCochainHomology
public import MathlibExt.Algebra.Homology.DerivedCategory.LeftDerivedMinus
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public meta import Mathlib.Tactic

/-!
# The actual bounded projective CE total as a derived model

Projective cells give projective total terms through the native total coproduct.
The original termwise bound and the recorded CE vanishing give the total bound.
Degree negation then produces a bounded-above K-projective cochain model.
Its earned augmentation quasi-isomorphism and the native left-derived counit
compute the derived value by termwise application to this actual total.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v w₁ w₂ w₁₂ wC uD vD wD

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {I₁ : Type w₁} {I₂ : Type w₂} {I₁₂ : Type w₁₂}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c₁₂ : ComplexShape I₁₂)
  [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂]
  (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c₁₂]

/-- Every term of an existing native total is projective when its actual cells are projective. -/
theorem projective_total_X
    (hP : ∀ p q, Projective ((K.X p).X q)) (n : I₁₂) :
    Projective ((K.total c₁₂).X n) where
  factors f e he := by
    letI : Epi e := he
    letI : ∀ p q, Projective ((K.X p).X q) := hP
    let l := fun (p : I₁) (q : I₂)
        (h : ComplexShape.π c₁ c₂ c₁₂ (p, q) = n) =>
      Projective.factorThru (K.ιTotal c₁₂ p q n h ≫ f) e
    refine ⟨K.totalDesc (c₁₂ := c₁₂) l, ?_⟩
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    exact (K.ι_totalDesc_assoc (c₁₂ := c₁₂) (i₁₂ := n) l p q h e).trans
      (Projective.factorThru_comp (K.ιTotal c₁₂ p q n h ≫ f) e)

end HomologicalComplex₂

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ}

/-- Native degree negation of the original complex, without changing its coefficients. -/
abbrev originalCochain (A : ChainComplex C ℤ) : CochainComplex C ℤ :=
  (ChainComplex.cochainComplexEquivalence C).functor.obj A

private theorem originalCochain_isStrictlyLE (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    (originalCochain A).IsStrictlyLE (-b) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro n hn
  change IsZero (A.X (-n))
  exact hA (-n) (by omega)

/-- The original bounded complex as the actual object of the native minus category. -/
def originalCochainMinus (A : ChainComplex C ℤ) (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) : CochainComplex.Minus C :=
  ⟨originalCochain A, -b, by exact originalCochain_isStrictlyLE b hA⟩

variable (Q : CartanEilenbergResolutionInt A)
  [Q.bicomplex.HasTotal (ComplexShape.down ℤ)]

/-- Native degree negation of the original projective sum total. -/
abbrev totalCochain : CochainComplex C ℤ :=
  (ChainComplex.cochainComplexEquivalence C).functor.obj Q.totalComplex

/-- The original CE projectivity data earn projectivity of every original total term. -/
theorem projective_totalComplex_X (n : ℤ) : Projective (Q.totalComplex.X n) :=
  HomologicalComplex₂.projective_total_X (ComplexShape.down ℤ) Q.bicomplex
    Q.projective n

/-- The earned original total bound becomes the corresponding native cochain upper bound. -/
theorem totalCochain_isStrictlyLE (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    Q.totalCochain.IsStrictlyLE (-b) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro n hn
  change IsZero ((Q.bicomplex.total (ComplexShape.down ℤ)).X (-n))
  exact Q.totalDegree_isZero_of_original_bound b (-n) hA (by omega)

/-- The actual CE sum total as a bounded-above cochain complex. -/
def totalCochainMinus (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) : CochainComplex.Minus C :=
  ⟨Q.totalCochain, -b, Q.totalCochain_isStrictlyLE b hA⟩

/-- Every term of the bounded CE cochain model retains the recorded projectivity. -/
theorem projective_totalCochainMinus_X (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) (n : ℤ) :
    Projective ((Q.totalCochainMinus b hA).obj.X n) :=
  Q.projective_totalComplex_X (-n)

/-- The actual bounded CE total is K-projective, by the native bounded-projective theorem. -/
theorem totalCochain_isKProjective (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) : Q.totalCochain.IsKProjective := by
  letI : Q.totalCochain.IsStrictlyLE (-b) := Q.totalCochain_isStrictlyLE b hA
  letI : ∀ n : ℤ, Projective (Q.totalCochain.X n) := fun n =>
    Q.projective_totalComplex_X (-n)
  exact CochainComplex.isKProjective_of_projective Q.totalCochain (-b)

variable [(resolutionZeroTarget A).HasTotal (ComplexShape.down ℤ)]

/-- The original augmentation, reindexed as the actual map of bounded cochain objects. -/
def totalCochainAugmentation (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    Q.totalCochainMinus b hA ⟶ originalCochainMinus A b hA :=
  ObjectProperty.homMk
    ((ChainComplex.cochainComplexEquivalence C).functor.map Q.totalAugmentation)

/-- The bounded model augmentation is a quasi-isomorphism through the earned CE total theorem. -/
theorem quasiIso_totalCochainAugmentation (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    QuasiIso (Q.totalCochainAugmentation b hA).hom := by
  change QuasiIso ((ChainComplex.cochainComplexEquivalence C).functor.map
    Q.totalAugmentation)
  exact (HomologicalComplex.quasiIso_cochainComplexEquivalence_map_iff
    Q.totalAugmentation).2 (Q.quasiIso_totalAugmentation_of_termwise_bound b hA)

variable [HasDerivedCategory.{wC} C]

/-- Localization inverts the actual earned CE augmentation. -/
def localizedTotalAugmentationIso (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    (DerivedCategory.Minus.Q C).obj (Q.totalCochainMinus b hA) ≅
      (DerivedCategory.Minus.Q C).obj (originalCochainMinus A b hA) := by
  let f := Q.totalCochainAugmentation b hA
  letI : QuasiIso f.hom := Q.quasiIso_totalCochainAugmentation b hA
  letI : IsIso ((DerivedCategory.Minus.Q C).map f) := by
    have h : IsIso (DerivedCategory.Q.map f.hom) := by infer_instance
    letI : IsIso (DerivedCategory.Minus.ι.map ((DerivedCategory.Minus.Q C).map f)) := by
      change IsIso (DerivedCategory.Q.map f.hom)
      exact h
    exact isIso_of_fully_faithful DerivedCategory.Minus.ι ((DerivedCategory.Minus.Q C).map f)
  exact asIso ((DerivedCategory.Minus.Q C).map f)

theorem localizedTotalAugmentationIso_hom (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    (Q.localizedTotalAugmentationIso b hA).hom =
      (DerivedCategory.Minus.Q C).map (Q.totalCochainAugmentation b hA) := rfl

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughProjectives C] (F : C ⥤ D) [F.Additive]

/-- Left derivation is computed by termwise application to the actual bounded CE total. -/
def leftDerivedTotalModelIso (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    F.leftDerivedFunctorMinus.obj
        ((DerivedCategory.Minus.Q C).obj (originalCochainMinus A b hA)) ≅
      (DerivedCategory.Minus.Q D).obj
        (F.mapCochainComplexMinus.obj (Q.totalCochainMinus b hA)) := by
  letI : ∀ n : ℤ, Projective ((Q.totalCochainMinus b hA).obj.X n) :=
    Q.projective_totalCochainMinus_X b hA
  exact (F.leftDerivedFunctorMinus.mapIso (Q.localizedTotalAugmentationIso b hA)).symm ≪≫
    F.leftDerivedFunctorMinusObjIso (Q.totalCochainMinus b hA)

/-- The model computation agrees with the native left-derived counit on the actual total. -/
theorem leftDerivedTotalModelIso_counit (b : ℤ)
    (hA : ∀ p : ℤ, p < b → IsZero (A.X p)) :
    F.leftDerivedFunctorMinus.map
        ((DerivedCategory.Minus.Q C).map (Q.totalCochainAugmentation b hA)) ≫
        (Q.leftDerivedTotalModelIso F b hA).hom =
      F.leftDerivedFunctorMinusCounit.app (Q.totalCochainMinus b hA) := by
  letI : ∀ n : ℤ, Projective ((Q.totalCochainMinus b hA).obj.X n) :=
    Q.projective_totalCochainMinus_X b hA
  let e := F.leftDerivedFunctorMinus.mapIso (Q.localizedTotalAugmentationIso b hA)
  rw [← Q.localizedTotalAugmentationIso_hom b hA]
  change e.hom ≫ (e.inv ≫
      (F.leftDerivedFunctorMinusObjIso (Q.totalCochainMinus b hA)).hom) =
    (F.leftDerivedFunctorMinusObjIso (Q.totalCochainMinus b hA)).hom
  exact e.hom_inv_id_assoc _

end CategoryTheory.CartanEilenbergResolutionInt
