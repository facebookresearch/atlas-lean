/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.Matrix.CyclicMoritaNaturality
public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.SBI

/-!
# Cyclic Morita compatibility with the SBI presentation

For a commutative ground ring k and a possibly noncommutative unital k-algebra A,
generalized matrix trace defines a morphism of the native two-column SBI
presentations. Its ordinary term is the homology of the first two cyclic columns;
its cyclic term is HC. The actual trace commutes with the period-two tail
comparison and hence with I, S and the native connecting map B.
For positive finite matrix rank, the ordinary and cyclic trace maps are the earned
homology isomorphisms. The presentation map itself also exists at rank zero.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open ModuleCat.Algebra.Hochschild

universe u v

namespace ModuleCat.Algebra.Hochschild.Matrix

variable (k : Type u) [CommRing k] (A : Type v) [Ring A] [Algebra k A]

/-- Generalized trace induces a morphism of the retained-column inclusion and
 cokernel sequence of the cyclic total. -/
def cyclicTraceTwoColumnSequenceMap (r : ℕ) :
    cyclicTwoColumnSequence k (Matrix (Fin r) (Fin r) A) ⟶ cyclicTwoColumnSequence k A :=
  partialTotalCokernelShortComplexMap (cyclicBicomplexTrace k A r) 1

/-- The ordinary component is the actual trace on the first two cyclic columns. -/
@[simp]
theorem cyclicTraceTwoColumnSequenceMap_τ₁ (r : ℕ) :
    (cyclicTraceTwoColumnSequenceMap k A r).τ₁ =
      (NonUnital.cyclicBicomplex k (Matrix (Fin r) (Fin r) A)).partialTotalHom
        (cyclicBicomplexTrace k A r) 1 := rfl

/-- The middle component is the actual cyclic-total trace. -/
@[simp]
theorem cyclicTraceTwoColumnSequenceMap_τ₂ (r : ℕ) :
    (cyclicTraceTwoColumnSequenceMap k A r).τ₂ = cyclicTotalTrace k A r := rfl

/-- The tail component is the native cokernel map induced by generalized trace. -/
@[simp]
theorem cyclicTraceTwoColumnSequenceMap_τ₃ (r : ℕ) :
    (cyclicTraceTwoColumnSequenceMap k A r).τ₃ =
      partialTotalCokernelMap (cyclicBicomplexTrace k A r) 1 := rfl

private theorem cyclicTrace_outerTail_square (r : ℕ) :
    HomologicalComplex.restrictionMap (cyclicBicomplexTrace k A r)
        (_root_.partialTotalOuterEmbedding 2) ≫ (cyclicOuterTailTwoIso k A).hom =
      (cyclicOuterTailTwoIso k (Matrix (Fin r) (Fin r) A)).hom ≫
        cyclicBicomplexTrace k A r := by
  apply HomologicalComplex.hom_ext
  intro p
  apply HomologicalComplex.hom_ext
  intro q
  change ((cyclicBicomplexTrace k A r).f (p + 2)).f q ≫
      ((cyclicOuterTailTwoIso k A).hom.f p).f q =
    ((cyclicOuterTailTwoIso k (Matrix (Fin r) (Fin r) A)).hom.f p).f q ≫
      ((cyclicBicomplexTrace k A r).f p).f q
  rw [cyclicBicomplexTrace_f_f, cyclicOuterTailTwoIso_hom_f_f,
    cyclicOuterTailTwoIso_hom_f_f, cyclicBicomplexTrace_f_f,
    Category.comp_id, Category.id_comp]

private theorem cyclicTrace_tailNat_square (r : ℕ) :
    partialTotalCokernelMap (cyclicBicomplexTrace k A r) 1 ≫
        (cyclicTwoColumnTailNatIso k A).hom =
      (cyclicTwoColumnTailNatIso k (Matrix (Fin r) (Fin r) A)).hom ≫
        HomologicalComplex.extendMap (cyclicTotalTrace k A r)
          (_root_.partialTotalOuterEmbedding 2) := by
  let C := ModuleCat.{max u v} k
  let R := NonUnital.cyclicBicomplex k (Matrix (Fin r) (Fin r) A)
  let T := NonUnital.cyclicBicomplex k A
  let F := totalFunctor C (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
  let e : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℕ) :=
    _root_.partialTotalOuterEmbedding 2
  let ψ : R ⟶ T := cyclicBicomplexTrace k A r
  let ψTail := HomologicalComplex.restrictionMap ψ e
  let aR := firstTwoColumnCokernelTailIso R
  let aT := firstTwoColumnCokernelTailIso T
  let pR := F.mapIso (cyclicOuterTailTwoIso k (Matrix (Fin r) (Fin r) A))
  let pT := F.mapIso (cyclicOuterTailTwoIso k A)
  let bR := (e.extendFunctor C).mapIso pR
  let bT := (e.extendFunctor C).mapIso pT
  have ha : partialTotalCokernelMap ψ 1 ≫ aT.hom =
      aR.hom ≫ HomologicalComplex.extendMap (F.map ψTail) e :=
    firstTwoColumnCokernelTailIso_hom_naturality ψ
  have hp : F.map ψTail ≫ pT.hom = pR.hom ≫ F.map ψ := by
    change F.map ψTail ≫ F.map (cyclicOuterTailTwoIso k A).hom =
      F.map (cyclicOuterTailTwoIso k (Matrix (Fin r) (Fin r) A)).hom ≫ F.map ψ
    erw [← F.map_comp, cyclicTrace_outerTail_square, F.map_comp]
  have hb : HomologicalComplex.extendMap (F.map ψTail) e ≫ bT.hom =
      bR.hom ≫ HomologicalComplex.extendMap (F.map ψ) e := by
    change HomologicalComplex.extendMap (F.map ψTail) e ≫
        HomologicalComplex.extendMap pT.hom e =
      HomologicalComplex.extendMap pR.hom e ≫ HomologicalComplex.extendMap (F.map ψ) e
    erw [← HomologicalComplex.extendMap_comp, hp, HomologicalComplex.extendMap_comp]
    rfl
  change partialTotalCokernelMap ψ 1 ≫ (aT.hom ≫ bT.hom) =
    (aR.hom ≫ bR.hom) ≫ HomologicalComplex.extendMap (F.map ψ) e
  calc
    partialTotalCokernelMap ψ 1 ≫ (aT.hom ≫ bT.hom) =
        (partialTotalCokernelMap ψ 1 ≫ aT.hom) ≫ bT.hom := (Category.assoc _ _ _).symm
    _ = (aR.hom ≫ HomologicalComplex.extendMap (F.map ψTail) e) ≫ bT.hom := by rw [ha]
    _ = aR.hom ≫ (HomologicalComplex.extendMap (F.map ψTail) e ≫ bT.hom) :=
      Category.assoc _ _ _
    _ = aR.hom ≫ (bR.hom ≫ HomologicalComplex.extendMap (F.map ψ) e) := by rw [hb]
    _ = (aR.hom ≫ bR.hom) ≫ HomologicalComplex.extendMap (F.map ψ) e :=
      (Category.assoc _ _ _).symm

private theorem cyclicTrace_tailInt_square (r : ℕ) :
    HomologicalComplex.extendMap (partialTotalCokernelMap (cyclicBicomplexTrace k A r) 1)
        (ComplexShape.embeddingDownNatToIntShift 0) ≫ (cyclicTwoColumnTailIso k A).hom =
      (cyclicTwoColumnTailIso k (Matrix (Fin r) (Fin r) A)).hom ≫
        HomologicalComplex.extendMap (cyclicTotalTrace k A r)
          (ComplexShape.embeddingDownNatToIntShift 2) := by
  let C := ModuleCat.{max u v} k
  let e₀ := ComplexShape.embeddingDownNatToIntShift 0
  let e₂ := ComplexShape.embeddingDownNatToIntShift 2
  let e : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℕ) :=
    _root_.partialTotalOuterEmbedding 2
  let ψ := cyclicTotalTrace k A r
  let q := partialTotalCokernelMap (cyclicBicomplexTrace k A r) 1
  let aR := (e₀.extendFunctor C).mapIso
    (cyclicTwoColumnTailNatIso k (Matrix (Fin r) (Fin r) A))
  let aT := (e₀.extendFunctor C).mapIso (cyclicTwoColumnTailNatIso k A)
  let bR := HomologicalComplex.extendNatAddIntIso
    (NonUnital.cyclicTotal k (Matrix (Fin r) (Fin r) A)) 2
  let bT := HomologicalComplex.extendNatAddIntIso (NonUnital.cyclicTotal k A) 2
  have ha : HomologicalComplex.extendMap q e₀ ≫ aT.hom =
      aR.hom ≫ HomologicalComplex.extendMap (HomologicalComplex.extendMap ψ e) e₀ := by
    change HomologicalComplex.extendMap q e₀ ≫
        HomologicalComplex.extendMap (cyclicTwoColumnTailNatIso k A).hom e₀ =
      HomologicalComplex.extendMap
          (cyclicTwoColumnTailNatIso k (Matrix (Fin r) (Fin r) A)).hom e₀ ≫
        HomologicalComplex.extendMap (HomologicalComplex.extendMap ψ e) e₀
    erw [← HomologicalComplex.extendMap_comp, cyclicTrace_tailNat_square,
      HomologicalComplex.extendMap_comp]
  have hb : HomologicalComplex.extendMap (HomologicalComplex.extendMap ψ e) e₀ ≫ bT.hom =
      bR.hom ≫ HomologicalComplex.extendMap ψ e₂ :=
    HomologicalComplex.extendNatAddIntIso_hom_naturality ψ 2
  change HomologicalComplex.extendMap q e₀ ≫ (aT.hom ≫ bT.hom) =
    (aR.hom ≫ bR.hom) ≫ HomologicalComplex.extendMap ψ e₂
  calc
    HomologicalComplex.extendMap q e₀ ≫ (aT.hom ≫ bT.hom) =
        (HomologicalComplex.extendMap q e₀ ≫ aT.hom) ≫ bT.hom := (Category.assoc _ _ _).symm
    _ = (aR.hom ≫ HomologicalComplex.extendMap (HomologicalComplex.extendMap ψ e) e₀) ≫
          bT.hom := by rw [ha]
    _ = aR.hom ≫ (HomologicalComplex.extendMap (HomologicalComplex.extendMap ψ e) e₀ ≫
          bT.hom) := Category.assoc _ _ _
    _ = aR.hom ≫ (bR.hom ≫ HomologicalComplex.extendMap ψ e₂) := by rw [hb]
    _ = (aR.hom ≫ bR.hom) ≫ HomologicalComplex.extendMap ψ e₂ :=
      (Category.assoc _ _ _).symm

/-- The actual generalized trace is a morphism of two-column SBI presentations.
 Its tail compatibility follows from the periodic bicomplex trace square. -/
def cyclicTraceSBIPresentationMap (r : ℕ) :
    cyclicConnesSBIPresentation k (Matrix (Fin r) (Fin r) A) ⟶
      cyclicConnesSBIPresentation k A where
  ordinaryMap := (cyclicTraceTwoColumnSequenceMap k A r).τ₁
  shortMap := cyclicTraceTwoColumnSequenceMap k A r
  ordinaryComparison_naturality := by
    change (cyclicTraceTwoColumnSequenceMap k A r).τ₁ ≫ 𝟙 _ =
      𝟙 _ ≫ (cyclicTraceTwoColumnSequenceMap k A r).τ₁
    rw [Category.comp_id, Category.id_comp]
  tailIso_naturality := cyclicTrace_tailInt_square k A r

/-- The generalized-trace presentation morphism induces the native SBI diagram map. -/
def cyclicTraceSBIDiagramMap (r : ℕ) :
    cyclicSBIDiagram k (Matrix (Fin r) (Fin r) A) ⟶ cyclicSBIDiagram k A :=
  (cyclicTraceSBIPresentationMap k A r).toSBIHom

/-- The ordinary SBI component is homology of the retained-column trace. -/
@[simp]
theorem cyclicTraceSBIDiagramMap_hMap (r n : ℕ) :
    (cyclicTraceSBIDiagramMap k A r).hMap n =
      homologyMap (cyclicTraceTwoColumnSequenceMap k A r).τ₁ n := rfl

/-- The cyclic SBI component is the actual generalized-trace homology map. -/
@[simp]
theorem cyclicTraceSBIDiagramMap_hcMap (r n : ℕ) :
    (cyclicTraceSBIDiagramMap k A r).hcMap n = cyclicHomologyTrace k A r n := rfl

/-- Positive-rank trace is a quasi-isomorphism on the first-two-column total. -/
theorem cyclicFirstTwoTrace_quasiIso (r : ℕ) (b : Fin r) :
    QuasiIso (cyclicTraceTwoColumnSequenceMap k A r).τ₁ := by
  change QuasiIso ((NonUnital.cyclicBicomplex k (Matrix (Fin r) (Fin r) A)).partialTotalHom
    (cyclicBicomplexTrace k A r) 1)
  exact HomologicalComplex₂.quasiIso_partialTotalHom_of_objwise
    (cyclicBicomplexTrace k A r) (cyclicBicomplexTrace_objwise_quasiIso k A r b) 1

/-- The earned ordinary-term Morita isomorphism acts on homology of the first two
 cyclic columns, the preferred ordinary term of the native SBI presentation. -/
def cyclicFirstTwoMoritaIso (r : ℕ) (b : Fin r) (n : ℕ) :
    (cyclicFirstTwoColumns k (Matrix (Fin r) (Fin r) A)).homology n ≅
      (cyclicFirstTwoColumns k A).homology n := by
  letI : QuasiIso (cyclicTraceTwoColumnSequenceMap k A r).τ₁ :=
    cyclicFirstTwoTrace_quasiIso k A r b
  exact isoOfQuasiIsoAt (cyclicTraceTwoColumnSequenceMap k A r).τ₁ n

/-- The ordinary-term Morita isomorphism is induced by the retained-column trace. -/
@[simp]
theorem cyclicFirstTwoMoritaIso_hom (r : ℕ) (b : Fin r) (n : ℕ) :
    (cyclicFirstTwoMoritaIso k A r b n).hom =
      homologyMap (cyclicTraceTwoColumnSequenceMap k A r).τ₁ n := rfl

/-- The earned Morita isomorphisms commute with the native SBI inclusion I. -/
@[reassoc]
theorem cyclicMoritaIso_SBI_I (r : ℕ) (b : Fin r) (n : ℕ) :
    (cyclicFirstTwoMoritaIso k A r b n).hom ≫ cyclicSBIInclusion k A n =
      cyclicSBIInclusion k (Matrix (Fin r) (Fin r) A) n ≫
        (cyclicMoritaIso k A r b n).hom := by
  change (cyclicTraceSBIDiagramMap k A r).hMap n ≫ cyclicSBIInclusion k A n =
    cyclicSBIInclusion k (Matrix (Fin r) (Fin r) A) n ≫
      (cyclicTraceSBIDiagramMap k A r).hcMap n
  exact (cyclicTraceSBIDiagramMap k A r).I_naturality n |>.symm

/-- The earned cyclic Morita isomorphism commutes with native periodicity S. -/
@[reassoc]
theorem cyclicMoritaIso_SBI_S (r : ℕ) (b : Fin r) (n : ℕ) :
    (cyclicMoritaIso k A r b (n + 2)).hom ≫ cyclicSBIPeriodicity k A n =
      cyclicSBIPeriodicity k (Matrix (Fin r) (Fin r) A) n ≫
        (cyclicMoritaIso k A r b n).hom := by
  change (cyclicTraceSBIDiagramMap k A r).hcMap (n + 2) ≫ cyclicSBIPeriodicity k A n =
    cyclicSBIPeriodicity k (Matrix (Fin r) (Fin r) A) n ≫
      (cyclicTraceSBIDiagramMap k A r).hcMap n
  exact (cyclicTraceSBIDiagramMap k A r).S_naturality n |>.symm

/-- The earned cyclic Morita isomorphism commutes with the native SBI connecting
 map B, through the earned ordinary-term first-two-column comparison. -/
@[reassoc]
theorem cyclicMoritaIso_SBI_B (r : ℕ) (b : Fin r) (n : ℕ) :
    (cyclicMoritaIso k A r b n).hom ≫ cyclicSBIConnecting k A n =
      cyclicSBIConnecting k (Matrix (Fin r) (Fin r) A) n ≫
        (cyclicFirstTwoMoritaIso k A r b (n + 1)).hom := by
  change (cyclicTraceSBIDiagramMap k A r).hcMap n ≫ cyclicSBIConnecting k A n =
    cyclicSBIConnecting k (Matrix (Fin r) (Fin r) A) n ≫
      (cyclicTraceSBIDiagramMap k A r).hMap (n + 1)
  exact (cyclicTraceSBIDiagramMap k A r).B_naturality n |>.symm

section AlgebraNaturality

variable {B : Type v} [Ring B] [Algebra k B]

/-- Entrywise algebra maps commute with the actual retained-column trace sequence map. -/
@[reassoc]
theorem cyclicTraceTwoColumnSequenceMap_naturality (f : A →ₐ[k] B) (r : ℕ) :
    cyclicTwoColumnSequenceMap (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom ≫
        cyclicTraceTwoColumnSequenceMap k B r =
      cyclicTraceTwoColumnSequenceMap k A r ≫
        cyclicTwoColumnSequenceMap f.toNonUnitalAlgHom := by
  change partialTotalCokernelShortComplexMap
      (NonUnital.cyclicBicomplexHom (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom) 1 ≫
      partialTotalCokernelShortComplexMap (cyclicBicomplexTrace k B r) 1 =
    partialTotalCokernelShortComplexMap (cyclicBicomplexTrace k A r) 1 ≫
      partialTotalCokernelShortComplexMap (NonUnital.cyclicBicomplexHom f.toNonUnitalAlgHom) 1
  rw [← partialTotalCokernelShortComplexMap_comp,
    ← partialTotalCokernelShortComplexMap_comp, cyclicBicomplexTrace_naturality]

/-- The generalized-trace morphism of native SBI presentations is natural for
 entrywise unital algebra maps, with all underlying sequence maps preserved. -/
@[reassoc]
theorem cyclicTraceSBIPresentationMap_naturality (f : A →ₐ[k] B) (r : ℕ) :
    cyclicConnesSBIPresentationMap (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom ≫
        cyclicTraceSBIPresentationMap k B r =
      cyclicTraceSBIPresentationMap k A r ≫
        cyclicConnesSBIPresentationMap f.toNonUnitalAlgHom := by
  apply CategoryTheory.ConnesSBIPresentation.hom_ext
  · change (cyclicTwoColumnSequenceMap (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom).τ₁ ≫
        (cyclicTraceTwoColumnSequenceMap k B r).τ₁ =
      (cyclicTraceTwoColumnSequenceMap k A r).τ₁ ≫
        (cyclicTwoColumnSequenceMap f.toNonUnitalAlgHom).τ₁
    rw [← ShortComplex.comp_τ₁, ← ShortComplex.comp_τ₁,
      cyclicTraceTwoColumnSequenceMap_naturality]
  · exact cyclicTraceTwoColumnSequenceMap_naturality k A f r

/-- The complete generalized-trace SBI homology diagram map is natural for
 entrywise algebra maps; the same morphism controls the I, S and B squares. -/
@[reassoc]
theorem cyclicTraceSBIDiagramMap_naturality (f : A →ₐ[k] B) (r : ℕ) :
    cyclicSBIDiagramMap (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom ≫
        cyclicTraceSBIDiagramMap k B r =
      cyclicTraceSBIDiagramMap k A r ≫ cyclicSBIDiagramMap f.toNonUnitalAlgHom := by
  change (cyclicConnesSBIPresentationMap
      (f.mapMatrix (m := Fin r)).toNonUnitalAlgHom).toSBIHom ≫
      (cyclicTraceSBIPresentationMap k B r).toSBIHom =
    (cyclicTraceSBIPresentationMap k A r).toSBIHom ≫
      (cyclicConnesSBIPresentationMap f.toNonUnitalAlgHom).toSBIHom
  rw [← CategoryTheory.ConnesSBIPresentation.Hom.toSBIHom_comp,
    ← CategoryTheory.ConnesSBIPresentation.Hom.toSBIHom_comp,
    cyclicTraceSBIPresentationMap_naturality]

end AlgebraNaturality

end ModuleCat.Algebra.Hochschild.Matrix
