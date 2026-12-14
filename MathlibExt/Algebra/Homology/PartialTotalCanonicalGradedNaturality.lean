/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalHomologyFiltrationNaturality
public import MathlibExt.Algebra.Homology.SpectralObjectCokernelENaturality

/-!
# Naturality of the original canonical graded comparison

The original canonical spectral term is presented by its native fixed-`E`
cokernel sequence. Its comparison to the actual homology-filtration graded
piece is computed on that sequence's epimorphism. The computation keeps the
original stage homology chart, image epimorphism and graded quotient map.

Naturality then follows from the original spectral-object morphism, native
fixed-`E` projection naturality and the earned homology-filtration image map.
No canonical-term or graded map is defined by conjugating the comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- The existing native fixed-`E` cokernel sequence at the original bottom,
adjacent and top filtration indices. Its third object is the canonical term. -/
abbrev partialTotalCanonicalGradedSequence
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (n p : ℕ) :
    ShortComplex C :=
  K.partialTotalSpectralObject.cokernelSequenceE
    (homOfLE (show (⊥ : EInt) ≤ partialTotalHomologyPreviousIndex p from bot_le))
    (homOfLE (partialTotalHomologyPreviousIndex_le p))
    (homOfLE (show ((p : ℤ) : EInt) ≤ ⊤ from le_top))
    (homOfLE (show (⊥ : EInt) ≤ ((p : ℤ) : EInt) from bot_le))
    (by subsingleton) (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (-(n : ℤ) + 1)

/-- The original spectral-object `EMap` on the canonical term at fixed indices. -/
abbrev partialTotalCanonicalGradedTermMap (φ : K ⟶ L) (n p : ℕ) :
    K.partialTotalCanonicalGradedTerm n p ⟶ L.partialTotalCanonicalGradedTerm n p :=
  CategoryTheory.Abelian.SpectralObject.Hom.EMap
    (horizontalCompleteFiltrationSpectralObjectMap φ)
    (homOfLE (show (⊥ : EInt) ≤ partialTotalHomologyPreviousIndex p from bot_le))
    (homOfLE (partialTotalHomologyPreviousIndex_le p))
    (homOfLE (show ((p : ℤ) : EInt) ≤ ⊤ from le_top))
    (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (-(n : ℤ) + 1)

/-- The native image-filtration map also preserves the original epimorphism
onto the image, with the actual stage homology map on the right. -/
@[reassoc]
theorem partialTotalHomologyFiltrationMapComponent_factor (φ : K ⟶ L) (n : ℕ) (i : EInt) :
    factorThruImage ((K.partialTotalHomologyToTotal n).app i) ≫
        partialTotalHomologyFiltrationMapComponent φ n i =
      (partialTotalHomologyNatTrans φ n).app i ≫
        factorThruImage ((L.partialTotalHomologyToTotal n).app i) :=
  image.factor_map _

/-- The original stage-image comparison preserves the epimorphism onto the
image in its actual stage homology coordinates. -/
@[reassoc]
theorem partialTotalSpectralStageImageIso_factor
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (n : ℕ) (i : EInt) :
    factorThruImage ((K.partialTotalSpectralObject.H (-(n : ℤ))).map
        (homMk₁ (𝟙 _) (homOfLE (show i ≤ (⊤ : EInt) from le_top)) (by subsingleton) :
          mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)) ⟶
            mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le)))) ≫
      (K.partialTotalSpectralStageImageIso n i).hom =
    (K.partialTotalSpectralStageHomologyIso n i).hom ≫
      factorThruImage ((K.partialTotalHomologyToTotal n).app i) :=
  image.factor_map _

/-- The original nested-image cokernel comparison preserves its canonical
projection. Only its target image coordinate enters this equation. -/
@[reassoc]
theorem partialTotalSpectralImageStepCokernelIso_π
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (n : ℕ) {i j : EInt} (h : i ≤ j) :
    cokernel.π (CategoryTheory.imageCompMap
      ((K.partialTotalSpectralObject.H (-(n : ℤ))).map
        (homMk₁ (𝟙 _) (homOfLE h) (by subsingleton) :
          mk₁ (homOfLE (show (⊥ : EInt) ≤ i from bot_le)) ⟶
            mk₁ (homOfLE (show (⊥ : EInt) ≤ j from bot_le))))
      ((K.partialTotalSpectralObject.H (-(n : ℤ))).map
        (homMk₁ (𝟙 _) (homOfLE (show j ≤ (⊤ : EInt) from le_top)) (by subsingleton) :
          mk₁ (homOfLE (show (⊥ : EInt) ≤ j from bot_le)) ⟶
            mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))))) ≫
      (K.partialTotalSpectralImageStepCokernelIso n h).hom =
    (K.partialTotalSpectralStageImageIso n j).hom ≫
      cokernel.π ((K.partialTotalHomologyFiltration n).diagram.map (homOfLE h)) := by
  apply cokernel.π_desc

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-`E` projection followed by the original nested-image quotient
comparison is the image epimorphism followed by its original cokernel map. -/
@[reassoc]
theorem partialTotalCanonicalGradedTermImageQuotientIso_g
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (n p : ℕ) :
    (K.partialTotalCanonicalGradedSequence n p).g ≫
        (K.partialTotalCanonicalGradedTermImageQuotientIso n p).hom =
      factorThruImage ((K.partialTotalSpectralObject.H (-(n : ℤ))).map
        (homMk₁ (𝟙 _) (homOfLE (show ((p : ℤ) : EInt) ≤ ⊤ from le_top))
          (by subsingleton) :
          mk₁ (homOfLE (show (⊥ : EInt) ≤ ((p : ℤ) : EInt) from bot_le)) ⟶
            mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le)))) ≫
        cokernel.π (CategoryTheory.imageCompMap
          ((K.partialTotalSpectralObject.H (-(n : ℤ))).map
            (homMk₁ (𝟙 _) (homOfLE (partialTotalHomologyPreviousIndex_le p))
              (by subsingleton) :
              mk₁ (homOfLE (show (⊥ : EInt) ≤ partialTotalHomologyPreviousIndex p
                from bot_le)) ⟶
                mk₁ (homOfLE (show (⊥ : EInt) ≤ ((p : ℤ) : EInt) from bot_le))))
          ((K.partialTotalSpectralObject.H (-(n : ℤ))).map
            (homMk₁ (𝟙 _) (homOfLE (show ((p : ℤ) : EInt) ≤ ⊤ from le_top))
              (by subsingleton) :
              mk₁ (homOfLE (show (⊥ : EInt) ≤ ((p : ℤ) : EInt) from bot_le)) ⟶
                mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))))) := by
  let X := K.partialTotalSpectralObject
  let f : (⊥ : EInt) ⟶ partialTotalHomologyPreviousIndex p := homOfLE bot_le
  let g := homOfLE (partialTotalHomologyPreviousIndex_le p)
  let h : ((p : ℤ) : EInt) ⟶ ⊤ := homOfLE le_top
  let fg : (⊥ : EInt) ⟶ ((p : ℤ) : EInt) := homOfLE bot_le
  let μ : (⊥ : EInt) ⟶ ⊤ := homOfLE bot_le
  have hfg : f ≫ g = fg := Subsingleton.elim _ _
  have hμ : fg ≫ h = μ := Subsingleton.elim _ _
  let n₀ : ℤ := -((n + 1 : ℕ) : ℤ)
  let n₁ : ℤ := -(n : ℤ)
  let n₂ : ℤ := -(n : ℤ) + 1
  let a := (X.H n₁).map (twoδ₂Toδ₁ f g fg hfg)
  let x := X.δ fg h n₀ n₁ (by dsimp [n₀, n₁]; omega)
  let b := (X.H n₁).map (twoδ₂Toδ₁ fg h μ hμ)
  let S : ShortComplex C := X.cokernelSequenceE f g h fg hfg n₀ n₁ n₂
  letI : Epi S.g := by dsimp only [S]; infer_instance
  let canonical : CokernelCofork S.f := CokernelCofork.ofπ S.g S.zero
  let standard : CokernelCofork S.f :=
    CokernelCofork.ofπ (cokernel.π S.f) (cokernel.condition S.f)
  have hCanonical : IsColimit canonical :=
    (X.cokernelSequenceE_exact f g h fg hfg n₀ n₁ n₂).gIsCokernel
  have hStandard : IsColimit standard := cokernelIsCokernel S.f
  let e : cokernel S.f ≅ S.X₃ :=
    IsColimit.coconePointUniqueUpToIso hStandard hCanonical
  have hInv : S.g ≫ e.inv = cokernel.π S.f :=
    IsColimit.comp_coconePointUniqueUpToIso_inv hStandard hCanonical WalkingParallelPair.one
  have hzero : x ≫ b = 0 := X.zero₁ fg h μ hμ n₀ n₁ (by dsimp [n₀, n₁]; omega)
  change S.g ≫ (e.inv ≫ CategoryTheory.imageQuotientForward a x b hzero) =
    factorThruImage b ≫ cokernel.π (CategoryTheory.imageCompMap a b)
  rw [← Category.assoc, hInv]
  exact CategoryTheory.cokernel_π_imageQuotientForward a x b hzero

/-- The actual canonical graded comparison computes on the original
fixed-`E` epimorphism through stage homology and its native image quotient. -/
@[reassoc]
theorem partialTotalCanonicalGradedTermIso_g_hom
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (n p : ℕ) :
    (K.partialTotalCanonicalGradedSequence n p).g ≫
        (K.partialTotalCanonicalGradedTermIso n p).hom =
      (K.partialTotalSpectralStageHomologyIso n ((p : ℤ) : EInt)).hom ≫
        factorThruImage ((K.partialTotalHomologyToTotal n).app ((p : ℤ) : EInt)) ≫
          K.partialTotalHomologyGradedπ n p := by
  dsimp only [partialTotalCanonicalGradedTermIso, Iso.trans_hom]
  rw [partialTotalCanonicalGradedTermImageQuotientIso_g_assoc,
    partialTotalSpectralImageStepCokernelIso_π]
  simpa only [Category.assoc] using
    partialTotalSpectralStageImageIso_factor K n ((p : ℤ) : EInt) =≫
      K.partialTotalHomologyGradedπ n p

/-- The original canonical-term comparison is natural under the actual
spectral `EMap` and the actual cokernel graded map of the bicomplex morphism. -/
@[reassoc]
theorem partialTotalCanonicalGradedTermIso_hom_naturality (φ : K ⟶ L) (n p : ℕ) :
    partialTotalCanonicalGradedTermMap φ n p ≫ (L.partialTotalCanonicalGradedTermIso n p).hom =
      (K.partialTotalCanonicalGradedTermIso n p).hom ≫ partialTotalHomologyGradedMap φ n p := by
  let Ω := horizontalCompleteFiltrationSpectralObjectMap φ
  have hNative := CategoryTheory.Abelian.SpectralObject.Hom.cokernelSequenceE_g_EMap Ω
    (homOfLE (show (⊥ : EInt) ≤ partialTotalHomologyPreviousIndex p from bot_le))
    (homOfLE (partialTotalHomologyPreviousIndex_le p))
    (homOfLE (show ((p : ℤ) : EInt) ≤ ⊤ from le_top))
    (homOfLE (show (⊥ : EInt) ≤ ((p : ℤ) : EInt) from bot_le))
    (by subsingleton) (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (-(n : ℤ) + 1)
  apply (cancel_epi (K.partialTotalCanonicalGradedSequence n p).g).1
  change (K.partialTotalCanonicalGradedSequence n p).g ≫
      CategoryTheory.Abelian.SpectralObject.Hom.EMap Ω _ _ _ _ _ _ ≫ _ = _
  rw [reassoc_of% hNative, partialTotalCanonicalGradedTermIso_g_hom,
    partialTotalCanonicalGradedTermIso_g_hom_assoc, partialTotalHomologyGradedπ_map]
  calc
    _ = (K.partialTotalSpectralStageHomologyIso n ((p : ℤ) : EInt)).hom ≫
        HomologicalComplex.homologyMap
          ((partialTotalEIntFiltrationNatTrans φ).app ((p : ℤ) : EInt)) n ≫
        factorThruImage ((L.partialTotalHomologyToTotal n).app ((p : ℤ) : EInt)) ≫
        L.partialTotalHomologyGradedπ n p := by
      simpa only [Ω, Category.assoc] using
        partialTotalSpectralStageHomologyIso_hom_bicomplex_naturality φ n ((p : ℤ) : EInt) =≫
          (factorThruImage ((L.partialTotalHomologyToTotal n).app ((p : ℤ) : EInt)) ≫
            L.partialTotalHomologyGradedπ n p)
    _ = _ := by
      simpa only [Category.assoc, partialTotalHomologyNatTrans_app] using
        (((K.partialTotalSpectralStageHomologyIso n ((p : ℤ) : EInt)).hom ≫=
          partialTotalHomologyFiltrationMapComponent_factor φ n ((p : ℤ) : EInt)).symm =≫
            L.partialTotalHomologyGradedπ n p)

end HomologicalComplex₂
