/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalComplexMap

/-!
# Coefficient comparison without a preservation assumption

An additive coefficient functor has a canonical map from the total of the
mapped bicomplex to the mapped original total. Its component is the map out
of the actual fiber coproduct determined by the mapped summand inclusions.
No preservation of that coproduct is needed to define the map or its
naturality. When the actual fiber coproducts are preserved, the comparison
is the inverse of the existing native map-total isomorphism.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD w₁ w₂ w₁₂

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (Φ : C ⥤ D) [Φ.Additive]
  {I₁ : Type w₁} {I₂ : Type w₂} {I₁₂ : Type w₁₂}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} (c₁₂ : ComplexShape I₁₂)
  [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂]
  (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c₁₂]
  [(mapBicomplex Φ K).HasTotal c₁₂]

/-- The canonical coefficient comparison in one total degree. Each summand
is sent by the actual image of its original total inclusion. -/
def totalCoefficientComparisonX (n : I₁₂) :
    ((mapBicomplex Φ K).total c₁₂).X n ⟶ Φ.obj ((K.total c₁₂).X n) :=
  (mapBicomplex Φ K).totalDesc (c₁₂ := c₁₂) (i₁₂ := n)
    (fun p q h => Φ.map (K.ιTotal c₁₂ p q n h))

/-- The comparison preserves the image of every individual total summand. -/
@[reassoc (attr := simp)]
theorem ιTotal_totalCoefficientComparisonX (p : I₁) (q : I₂) (n : I₁₂)
    (h : ComplexShape.π c₁ c₂ c₁₂ (p, q) = n) :
    (mapBicomplex Φ K).ιTotal c₁₂ p q n h ≫
        totalCoefficientComparisonX Φ c₁₂ K n =
      Φ.map (K.ιTotal c₁₂ p q n h) := by
  simp only [totalCoefficientComparisonX, ι_totalDesc]

/-- The same formula applies to an inclusion which is zero off its fiber. -/
@[reassoc (attr := simp)]
theorem ιTotalOrZero_totalCoefficientComparisonX (p : I₁) (q : I₂) (n : I₁₂) :
    (mapBicomplex Φ K).ιTotalOrZero c₁₂ p q n ≫
        totalCoefficientComparisonX Φ c₁₂ K n =
      Φ.map (K.ιTotalOrZero c₁₂ p q n) := by
  by_cases h : ComplexShape.π c₁ c₂ c₁₂ (p, q) = n
  · rw [(mapBicomplex Φ K).ιTotalOrZero_eq c₁₂ p q n h,
      K.ιTotalOrZero_eq c₁₂ p q n h]
    exact ιTotal_totalCoefficientComparisonX Φ c₁₂ K p q n h
  · rw [(mapBicomplex Φ K).ιTotalOrZero_eq_zero c₁₂ p q n h,
      K.ιTotalOrZero_eq_zero c₁₂ p q n h, zero_comp, Φ.map_zero]

/-- The horizontal differential keeps its existing totalization sign. -/
@[reassoc (attr := simp)]
theorem d₁_totalCoefficientComparisonX (p : I₁) (q : I₂) (n : I₁₂) :
    (mapBicomplex Φ K).d₁ c₁₂ p q n ≫
        totalCoefficientComparisonX Φ c₁₂ K n =
      Φ.map (K.d₁ c₁₂ p q n) := by
  by_cases hp : c₁.Rel p (c₁.next p)
  · rw [(mapBicomplex Φ K).d₁_eq' c₁₂ hp q n, K.d₁_eq' c₁₂ hp q n]
    simp only [Linear.units_smul_comp, Category.assoc,
      ιTotalOrZero_totalCoefficientComparisonX, Functor.map_units_smul,
      Functor.map_comp]
    rfl
  · rw [(mapBicomplex Φ K).d₁_eq_zero c₁₂ p q n hp,
      K.d₁_eq_zero c₁₂ p q n hp, zero_comp, Φ.map_zero]

/-- The vertical differential keeps its existing totalization sign. -/
@[reassoc (attr := simp)]
theorem d₂_totalCoefficientComparisonX (p : I₁) (q : I₂) (n : I₁₂) :
    (mapBicomplex Φ K).d₂ c₁₂ p q n ≫
        totalCoefficientComparisonX Φ c₁₂ K n =
      Φ.map (K.d₂ c₁₂ p q n) := by
  by_cases hq : c₂.Rel q (c₂.next q)
  · rw [(mapBicomplex Φ K).d₂_eq' c₁₂ p hq n, K.d₂_eq' c₁₂ p hq n]
    simp only [Linear.units_smul_comp, Category.assoc,
      ιTotalOrZero_totalCoefficientComparisonX, Functor.map_units_smul,
      Functor.map_comp]
    rfl
  · rw [(mapBicomplex Φ K).d₂_eq_zero c₁₂ p q n hq,
      K.d₂_eq_zero c₁₂ p q n hq, zero_comp, Φ.map_zero]

/-- The coproduct comparison is compatible with the total differentials. -/
theorem totalCoefficientComparisonX_d (n m : I₁₂) :
    totalCoefficientComparisonX Φ c₁₂ K n ≫ Φ.map ((K.total c₁₂).d n m) =
      ((mapBicomplex Φ K).total c₁₂).d n m ≫
        totalCoefficientComparisonX Φ c₁₂ K m := by
  apply total.hom_ext
  intro p q h
  rw [← Category.assoc, ιTotal_totalCoefficientComparisonX, ← Φ.map_comp]
  simp only [total_d, Preadditive.comp_add, ι_D₁, ι_D₂,
    Functor.map_add, Preadditive.add_comp]
  rw [ι_D₁_assoc, ι_D₂_assoc,
    d₁_totalCoefficientComparisonX, d₂_totalCoefficientComparisonX]

/-- Totalize after applying coefficients, then compare with applying
coefficients to the original total. Only existence of the two totals is
required; preservation of their coproducts is a separate isomorphism result. -/
def totalCoefficientComparison :
    (mapBicomplex Φ K).total c₁₂ ⟶
      (Φ.mapHomologicalComplex c₁₂).obj (K.total c₁₂) where
  f n := totalCoefficientComparisonX Φ c₁₂ K n
  comm' n m _ := totalCoefficientComparisonX_d Φ c₁₂ K n m

@[simp]
theorem totalCoefficientComparison_f (n : I₁₂) :
    (totalCoefficientComparison Φ c₁₂ K).f n =
      totalCoefficientComparisonX Φ c₁₂ K n := rfl

variable {K}
  {L : HomologicalComplex₂ C c₁ c₂} [L.HasTotal c₁₂]
  [(mapBicomplex Φ L).HasTotal c₁₂]

/-- Coefficient comparison is natural in a bicomplex morphism. -/
@[reassoc]
theorem totalCoefficientComparison_naturality (f : K ⟶ L) :
    total.map ((mapBicomplexFunctor Φ).map f) c₁₂ ≫
        totalCoefficientComparison Φ c₁₂ L =
      totalCoefficientComparison Φ c₁₂ K ≫
        (Φ.mapHomologicalComplex c₁₂).map (total.map f c₁₂) := by
  apply HomologicalComplex.hom_ext
  intro n
  change (total.map ((mapBicomplexFunctor Φ).map f) c₁₂).f n ≫
      totalCoefficientComparisonX Φ c₁₂ L n =
    totalCoefficientComparisonX Φ c₁₂ K n ≫ Φ.map ((total.map f c₁₂).f n)
  apply total.hom_ext
  intro p q h
  calc
    _ = ((((mapBicomplexFunctor Φ).map f).f p).f q) ≫
        Φ.map (L.ιTotal c₁₂ p q n h) := by
      rw [ιTotal_map_assoc, ιTotal_totalCoefficientComparisonX]
    _ = Φ.map ((f.f p).f q) ≫ Φ.map (L.ιTotal c₁₂ p q n h) := rfl
    _ = Φ.map ((f.f p).f q ≫ L.ιTotal c₁₂ p q n h) :=
      (Φ.map_comp _ _).symm
    _ = Φ.map (K.ιTotal c₁₂ p q n h ≫ (total.map f c₁₂).f n) := by
      rw [ιTotal_map]
    _ = Φ.map (K.ιTotal c₁₂ p q n h) ≫ Φ.map ((total.map f c₁₂).f n) :=
      Φ.map_comp _ _
    _ = _ := by rw [← Category.assoc, ιTotal_totalCoefficientComparisonX]

section FiniteFibers

variable (K)
  [FiniteTotalFibers c₁ c₂ c₁₂]

/-- For finite total fibers, the additive functor earns the coproduct
preservation needed by the existing per-bicomplex map-total engine. -/
theorem totalCoefficientComparison_eq_native_inv :
    totalCoefficientComparison Φ c₁₂ K =
      (mapTotalIsoOfHasTotal Φ c₁₂ K).inv := by
  apply HomologicalComplex.hom_ext
  intro n
  change totalCoefficientComparisonX Φ c₁₂ K n =
    (mapTotalXIsoOfHasTotal Φ c₁₂ K n).inv
  apply total.hom_ext
  intro p q h
  rw [ιTotal_totalCoefficientComparisonX,
    mapped_ιTotal_comp_mapTotalXIsoOfHasTotal_inv]

end FiniteFibers

section PreservedFibers

variable (K)
  [∀ n, PreservesColimit
    (Discrete.functor (K.toGradedObject.mapObjFun
      (ComplexShape.π c₁ c₂ c₁₂) n)) Φ]

/-- The comparison is an isomorphism when the required coproducts are
preserved. This is derived from preservation, not assumed of the outcome. -/
instance isIso_totalCoefficientComparison :
    IsIso (totalCoefficientComparison Φ c₁₂ K) := by
  have : ∀ n, IsIso ((totalCoefficientComparison Φ c₁₂ K).f n) := fun n => by
    let : HasCoproduct (K.toGradedObject.mapObjFun
      (ComplexShape.π c₁ c₂ c₁₂) n) := inferInstance
    let : HasCoproduct (fun j => Φ.obj (K.toGradedObject.mapObjFun
        (ComplexShape.π c₁ c₂ c₁₂) n j)) := by
      change HasCoproduct ((mapBicomplex Φ K).toGradedObject.mapObjFun
        (ComplexShape.π c₁ c₂ c₁₂) n)
      infer_instance
    have h : totalCoefficientComparisonX Φ c₁₂ K n =
        (PreservesCoproduct.iso Φ (K.toGradedObject.mapObjFun
          (ComplexShape.π c₁ c₂ c₁₂) n)).inv := by
      apply total.hom_ext
      intro p q hpq
      rw [ιTotal_totalCoefficientComparisonX]
      change Φ.map (Sigma.ι (K.toGradedObject.mapObjFun
          (ComplexShape.π c₁ c₂ c₁₂) n) ⟨(p, q), hpq⟩) =
        Sigma.ι (fun j => Φ.obj (K.toGradedObject.mapObjFun
          (ComplexShape.π c₁ c₂ c₁₂) n j)) ⟨(p, q), hpq⟩ ≫
          (PreservesCoproduct.iso Φ (K.toGradedObject.mapObjFun
            (ComplexShape.π c₁ c₂ c₁₂) n)).inv
      simpa only [PreservesCoproduct.inv_hom] using
        (ι_comp_sigmaComparison Φ (K.toGradedObject.mapObjFun
          (ComplexShape.π c₁ c₂ c₁₂) n) ⟨(p, q), hpq⟩).symm
    change IsIso (totalCoefficientComparisonX Φ c₁₂ K n)
    rw [h]
    exact Iso.isIso_inv _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The actual canonical comparison, with its isomorphism earned by preservation
of the required coproducts, including genuinely infinite total fibers. -/
def totalCoefficientIso :
    (mapBicomplex Φ K).total c₁₂ ≅
      (Φ.mapHomologicalComplex c₁₂).obj (K.total c₁₂) :=
  asIso (totalCoefficientComparison Φ c₁₂ K)

@[simp]
theorem totalCoefficientIso_hom :
    (totalCoefficientIso Φ c₁₂ K).hom =
      totalCoefficientComparison Φ c₁₂ K :=
  rfl

end PreservedFibers

section Composition

universe uE vE

variable {E : Type uE} [Category.{vE} E] [Preadditive E]
  (Ψ : D ⥤ E) [Ψ.Additive]
  [(mapBicomplex Ψ (mapBicomplex Φ K)).HasTotal c₁₂]

/-- Successive coefficient changes compose through their actual canonical
comparison maps. This needs no preservation hypothesis for either functor. -/
theorem totalCoefficientComparison_comp :
    let ε : mapBicomplex Ψ (mapBicomplex Φ K) ≅ mapBicomplex (Φ ⋙ Ψ) K :=
      (Functor.mapHomologicalComplexCompIso
        (Functor.mapHomologicalComplexCompIso (Iso.refl (Φ ⋙ Ψ)) c₂) c₁).app K
    letI : (mapBicomplex (Φ ⋙ Ψ) K).HasTotal c₁₂ := hasTotal_of_iso ε c₁₂
    totalCoefficientComparison (Φ ⋙ Ψ) c₁₂ K =
      total.map ε.inv c₁₂ ≫
        totalCoefficientComparison Ψ c₁₂ (mapBicomplex Φ K) ≫
        (Ψ.mapHomologicalComplex c₁₂).map (totalCoefficientComparison Φ c₁₂ K) ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (Φ ⋙ Ψ)) c₁₂).hom.app
          (K.total c₁₂) := by
  let ε : mapBicomplex Ψ (mapBicomplex Φ K) ≅ mapBicomplex (Φ ⋙ Ψ) K :=
    (Functor.mapHomologicalComplexCompIso
      (Functor.mapHomologicalComplexCompIso (Iso.refl (Φ ⋙ Ψ)) c₂) c₁).app K
  let : (mapBicomplex (Φ ⋙ Ψ) K).HasTotal c₁₂ := hasTotal_of_iso ε c₁₂
  change totalCoefficientComparison (Φ ⋙ Ψ) c₁₂ K =
    total.map ε.inv c₁₂ ≫ totalCoefficientComparison Ψ c₁₂ (mapBicomplex Φ K) ≫
      (Ψ.mapHomologicalComplex c₁₂).map (totalCoefficientComparison Φ c₁₂ K) ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl (Φ ⋙ Ψ)) c₁₂).hom.app (K.total c₁₂)
  apply HomologicalComplex.hom_ext
  intro n
  apply total.hom_ext
  intro p q h
  change (mapBicomplex (Φ ⋙ Ψ) K).ιTotal c₁₂ p q n h ≫
      totalCoefficientComparisonX (Φ ⋙ Ψ) c₁₂ K n =
    (mapBicomplex (Φ ⋙ Ψ) K).ιTotal c₁₂ p q n h ≫
      (total.map ε.inv c₁₂).f n ≫
      totalCoefficientComparisonX Ψ c₁₂ (mapBicomplex Φ K) n ≫
      Ψ.map (totalCoefficientComparisonX Φ c₁₂ K n) ≫ 𝟙 _
  rw [ιTotal_totalCoefficientComparisonX, ← Category.assoc, ιTotal_map]
  change Ψ.map (Φ.map (K.ιTotal c₁₂ p q n h)) =
    (𝟙 _ ≫ (mapBicomplex Ψ (mapBicomplex Φ K)).ιTotal c₁₂ p q n h) ≫
      totalCoefficientComparisonX Ψ c₁₂ (mapBicomplex Φ K) n ≫
      Ψ.map (totalCoefficientComparisonX Φ c₁₂ K n) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  rw [← Category.assoc, ιTotal_totalCoefficientComparisonX,
    ← Ψ.map_comp, ιTotal_totalCoefficientComparisonX]

end Composition

end HomologicalComplex₂
