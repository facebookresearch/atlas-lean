/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ConnesSBI
public import MathlibExt.Algebra.Homology.ExactFunctorConnecting
public import MathlibExt.Algebra.Homology.Embedding.MapExtendHomology
public import MathlibExt.Algebra.Homology.SBISequence.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Exact-functor transport of SBI presentations

An additive exact functor maps the actual ordinary complex, short exact
complex sequence and ordinary comparison of a Connes SBI presentation.
The even tail comparison is transported using the existing native
degreewise functor and zero-extension isomorphisms at offsets zero and two.

The category and hom universes remain independent. All homology and
connecting-map comparisons use the canonical exact-functor comparisons;
no SBI or homology-comparison outcome is supplied as an input.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits HomologicalComplex

universe u v u' v'

namespace CategoryTheory.ConnesSBIPresentation

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The exact functor maps all chain-level inputs of the existing SBI presentation. -/
def mapFunctor : ConnesSBIPresentation (A := C) ⥤ ConnesSBIPresentation (A := D) := by
  let FN := F.mapHomologicalComplex (ComplexShape.down ℕ)
  let FZ := F.mapHomologicalComplex (ComplexShape.down ℤ)
  let e₀ := ComplexShape.embeddingDownNatToIntShift 0
  let e₂ := ComplexShape.embeddingDownNatToIntShift 2
  let N₀ := F.mapHomologicalComplexExtendIso e₀
  let N₂ := F.mapHomologicalComplexExtendIso e₂
  refine
    { obj := fun P =>
        { ordinary := FN.obj P.ordinary
          shortComplex := P.shortComplex.map FN
          shortExact := P.shortExact.map_of_exact FN
          ordinaryComparison := FN.map P.ordinaryComparison
          ordinaryComparisonQuasiIso := by
            letI := P.ordinaryComparisonQuasiIso
            infer_instance
          tailIso := (N₀.app P.shortComplex.X₃) ≪≫ FZ.mapIso P.tailIso ≪≫
            (N₂.app P.shortComplex.X₂).symm }
      map := fun {P Q} φ =>
        { ordinaryMap := FN.map φ.ordinaryMap
          shortMap := (FN.mapShortComplex).map φ.shortMap
          ordinaryComparison_naturality := by
            rw [← FN.map_comp, ← FN.map_comp, φ.ordinaryComparison_naturality]
          tailIso_naturality := by
            let qMap := φ.shortMap.τ₃
            let tMap := φ.shortMap.τ₂
            have h₀ := N₀.hom.naturality qMap
            have h₂ := N₂.inv.naturality tMap
            have hTail : FZ.map (HomologicalComplex.extendMap qMap e₀) ≫
                FZ.map Q.tailIso.hom =
                FZ.map P.tailIso.hom ≫ FZ.map (HomologicalComplex.extendMap tMap e₂) := by
              rw [← FZ.map_comp, ← FZ.map_comp, φ.tailIso_naturality]
            change HomologicalComplex.extendMap (FN.map qMap) e₀ ≫
                (N₀.app Q.shortComplex.X₃).hom ≫
                FZ.map Q.tailIso.hom ≫ (N₂.app Q.shortComplex.X₂).inv =
              (N₀.app P.shortComplex.X₃).hom ≫ FZ.map P.tailIso.hom ≫
                (N₂.app P.shortComplex.X₂).inv ≫
                HomologicalComplex.extendMap (FN.map tMap) e₂
            calc
              _ = (N₀.app P.shortComplex.X₃).hom ≫
                  FZ.map (HomologicalComplex.extendMap qMap e₀) ≫
                  FZ.map Q.tailIso.hom ≫ (N₂.app Q.shortComplex.X₂).inv := by
                simpa only [Category.assoc] using congrArg
                  (fun m => m ≫ FZ.map Q.tailIso.hom ≫ (N₂.app Q.shortComplex.X₂).inv) h₀
              _ = (N₀.app P.shortComplex.X₃).hom ≫ FZ.map P.tailIso.hom ≫
                  FZ.map (HomologicalComplex.extendMap tMap e₂) ≫
                  (N₂.app Q.shortComplex.X₂).inv := by
                simpa only [Category.assoc] using congrArg
                  (fun m => (N₀.app P.shortComplex.X₃).hom ≫ m ≫
                    (N₂.app Q.shortComplex.X₂).inv) hTail
              _ = _ := by
                simpa only [Category.assoc] using congrArg
                  (fun m => (N₀.app P.shortComplex.X₃).hom ≫ FZ.map P.tailIso.hom ≫ m) h₂
        }
      map_id := ?_
      map_comp := ?_ }
  · intro P
    apply hom_ext
    · exact FN.map_id _
    · exact (FN.mapShortComplex).map_id _
  · intro P Q R φ ψ
    apply hom_ext
    · exact FN.map_comp _ _
    · exact (FN.mapShortComplex).map_comp _ _

/-- The mapped ordinary term is the actual degreewise image of the original ordinary complex. -/
@[simp]
theorem map_functor_ordinary (P : ConnesSBIPresentation (A := C)) :
    ((mapFunctor F).obj P).ordinary =
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.ordinary := rfl

/-- The mapped sequence is the actual functor image of the original short complex. -/
@[simp]
theorem map_functor_shortComplex (P : ConnesSBIPresentation (A := C)) :
    ((mapFunctor F).obj P).shortComplex =
      P.shortComplex.map (F.mapHomologicalComplex (ComplexShape.down ℕ)) := rfl

/-- Exact-functor homology carries the mapped ordinary comparison to its original image. -/
@[reassoc]
theorem map_hIso_hom (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (((mapFunctor F).obj P).hIso n).hom ≫
        ((HomologicalComplex.mapHomologyFunctorIso n F).app P.shortComplex.X₁).hom =
      ((HomologicalComplex.mapHomologyFunctorIso n F).app P.ordinary).hom ≫
        F.map (P.hIso n).hom :=
  (HomologicalComplex.mapHomologyFunctorIso n F).hom.naturality P.ordinaryComparison

/-- Exact-functor homology preserves the canonical period-two tail coordinate
 of the presentation. -/
@[reassoc]
theorem map_tailHomologyIso_hom (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (((mapFunctor F).obj P).tailHomologyIso n).hom ≫
        ((HomologicalComplex.mapHomologyFunctorIso n F).app P.shortComplex.X₂).hom =
      ((HomologicalComplex.mapHomologyFunctorIso (n + 2) F).app P.shortComplex.X₃).hom ≫
        F.map (P.tailHomologyIso n).hom := by
  let FN := F.mapHomologicalComplex (ComplexShape.down ℕ)
  let FZ := F.mapHomologicalComplex (ComplexShape.down ℤ)
  let Q := P.shortComplex.X₃
  let T := P.shortComplex.X₂
  let d₁ : ℤ := 0 + ((n + 2 : ℕ) : ℤ)
  let d₂ : ℤ := 2 + (n : ℤ)
  have hd : d₁ = d₂ := by dsimp only [d₁, d₂]; omega
  let E (K : ChainComplex C ℕ) (b : ℤ) (m : ℕ) :=
    HomologicalComplex.homologyIsoExtendDownNatToIntShift K b m
  let EF (K : ChainComplex C ℕ) (b : ℤ) (m : ℕ) :=
    HomologicalComplex.homologyIsoExtendDownNatToIntShift (FN.obj K) b m
  let α (K : ChainComplex C ℕ) (m : ℕ) :=
    (HomologicalComplex.mapHomologyFunctorIso m F).app K
  let Ψ (K : ChainComplex C ℕ) (b : ℤ) (i : ℤ) :
      ((FN.obj K).extend (ComplexShape.embeddingDownNatToIntShift b)).homology i ≅
        F.obj ((K.extend (ComplexShape.embeddingDownNatToIntShift b)).homology i) :=
    HomologicalComplex.homologyMapIso
        ((F.mapHomologicalComplexExtendIso (ComplexShape.embeddingDownNatToIntShift b)).app K) i ≪≫
      (HomologicalComplex.mapHomologyFunctorIso i F).app
        (K.extend (ComplexShape.embeddingDownNatToIntShift b))
  have hE (K : ChainComplex C ℕ) (b : ℤ) (m : ℕ) :
      (EF K b m).hom ≫ (α K m).hom =
        (Ψ K b (b + m)).hom ≫ F.map (E K b m).hom := by
    have h := F.mapHomologicalComplexExtendIso_homology
      (ComplexShape.embeddingDownNatToIntShift b) K m (b + m) rfl
    simpa only [EF, E, Ψ, α, Iso.trans_hom,
      HomologicalComplex.homologyIsoExtendDownNatToIntShift,
      HomologicalComplex.homologyFunctorExtendDownNatToIntShiftIso,
      HomologicalComplex.extendHomologyFunctorIso_hom_app] using h.symm
  let a₀ := (EF Q 0 (n + 2)).inv
  let a₁ := HomologicalComplex.homologyMap (((mapFunctor F).obj P).tailIso.hom) d₁
  let a₂ := (HomologicalComplex.homologyIsoOfEq
    ((FN.obj T).extend (ComplexShape.embeddingDownNatToIntShift 2)) hd).hom
  let a₃ := (EF T 2 n).hom
  let b₀ := F.map (E Q 0 (n + 2)).inv
  let b₁ := F.map (HomologicalComplex.homologyMap P.tailIso.hom d₁)
  let b₂ := F.map (HomologicalComplex.homologyIsoOfEq
    (T.extend (ComplexShape.embeddingDownNatToIntShift 2)) hd).hom
  let b₃ := F.map (E T 2 n).hom
  let u₀ := (α Q (n + 2)).hom
  let u₁ := (Ψ Q 0 d₁).hom
  let u₂ := (Ψ T 2 d₁).hom
  let u₃ := (Ψ T 2 d₂).hom
  let u₄ := (α T n).hom
  have h₀ : a₀ ≫ u₁ = u₀ ≫ b₀ := by
    apply (cancel_mono (F.map (E Q 0 (n + 2)).hom)).1
    have he := hE Q 0 (n + 2)
    change (EF Q 0 (n + 2)).inv ≫
        ((Ψ Q 0 d₁).hom ≫ F.map (E Q 0 (n + 2)).hom) =
      u₀ ≫ F.map (E Q 0 (n + 2)).inv ≫ F.map (E Q 0 (n + 2)).hom
    rw [← he, Iso.inv_hom_id_assoc]
    rw [← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]
  have h₁ : a₁ ≫ u₂ = u₁ ≫ b₁ := by
    let eQ := (F.mapHomologicalComplexExtendIso
      (ComplexShape.embeddingDownNatToIntShift 0)).app Q
    let eT := (F.mapHomologicalComplexExtendIso
      (ComplexShape.embeddingDownNatToIntShift 2)).app T
    let βQ := (HomologicalComplex.mapHomologyFunctorIso d₁ F).app
      (Q.extend (ComplexShape.embeddingDownNatToIntShift 0))
    let βT := (HomologicalComplex.mapHomologyFunctorIso d₁ F).app
      (T.extend (ComplexShape.embeddingDownNatToIntShift 2))
    have hc : HomologicalComplex.homologyMap eT.inv d₁ ≫
        HomologicalComplex.homologyMap eT.hom d₁ = 𝟙 _ :=
      (HomologicalComplex.homologyMapIso eT d₁).inv_hom_id
    have hcancel : HomologicalComplex.homologyMap eT.inv d₁ ≫
        HomologicalComplex.homologyMap eT.hom d₁ ≫ βT.hom = βT.hom := by
      rw [← Category.assoc, hc, Category.id_comp]
    have hn := (HomologicalComplex.mapHomologyFunctorIso d₁ F).hom.naturality P.tailIso.hom
    change HomologicalComplex.homologyMap (eQ.hom ≫ FZ.map P.tailIso.hom ≫ eT.inv) d₁ ≫
        HomologicalComplex.homologyMap eT.hom d₁ ≫ βT.hom =
      HomologicalComplex.homologyMap eQ.hom d₁ ≫ βQ.hom ≫ b₁
    simp only [HomologicalComplex.homologyMap_comp, Category.assoc, hcancel]
    exact congrArg (fun m => HomologicalComplex.homologyMap eQ.hom d₁ ≫ m) hn
  have hdegree {i j : ℤ} (hij : i = j) :
      (HomologicalComplex.homologyIsoOfEq
        ((FN.obj T).extend (ComplexShape.embeddingDownNatToIntShift 2)) hij).hom ≫
        (Ψ T 2 j).hom =
      (Ψ T 2 i).hom ≫ F.map (HomologicalComplex.homologyIsoOfEq
        (T.extend (ComplexShape.embeddingDownNatToIntShift 2)) hij).hom := by
    cases hij
    simp only [HomologicalComplex.homologyIsoOfEq_refl, Iso.refl_hom,
      F.map_id, Category.id_comp, Category.comp_id]
  have h₂ : a₂ ≫ u₃ = u₂ ≫ b₂ := hdegree hd
  have h₃ : a₃ ≫ u₄ = u₃ ≫ b₃ := hE T 2 n
  change (a₀ ≫ a₁ ≫ a₂ ≫ a₃) ≫ u₄ =
    u₀ ≫ F.map ((E Q 0 (n + 2)).inv ≫
      HomologicalComplex.homologyMap P.tailIso.hom d₁ ≫
        (HomologicalComplex.homologyIsoOfEq
          (T.extend (ComplexShape.embeddingDownNatToIntShift 2)) hd).hom ≫ (E T 2 n).hom)
  rw [F.map_comp, F.map_comp, F.map_comp]
  change (a₀ ≫ a₁ ≫ a₂ ≫ a₃) ≫ u₄ = u₀ ≫ b₀ ≫ b₁ ≫ b₂ ≫ b₃
  calc
    _ = a₀ ≫ a₁ ≫ a₂ ≫ u₃ ≫ b₃ := by
      simpa only [Category.assoc] using congrArg (fun m => a₀ ≫ a₁ ≫ a₂ ≫ m) h₃
    _ = a₀ ≫ a₁ ≫ u₂ ≫ b₂ ≫ b₃ := by
      simpa only [Category.assoc] using congrArg (fun m => a₀ ≫ a₁ ≫ m ≫ b₃) h₂
    _ = a₀ ≫ u₁ ≫ b₁ ≫ b₂ ≫ b₃ := by
      simpa only [Category.assoc] using congrArg (fun m => a₀ ≫ m ≫ b₂ ≫ b₃) h₁
    _ = u₀ ≫ b₀ ≫ b₁ ≫ b₂ ≫ b₃ := by
      simpa only [Category.assoc] using congrArg (fun m => m ≫ b₁ ≫ b₂ ≫ b₃) h₀

/-- The inverse ordinary coordinate is also the canonical exact-functor coordinate. -/
@[reassoc]
theorem map_hIso_inv (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (((mapFunctor F).obj P).hIso n).inv ≫
        ((HomologicalComplex.mapHomologyFunctorIso n F).app P.ordinary).hom =
      ((HomologicalComplex.mapHomologyFunctorIso n F).app P.shortComplex.X₁).hom ≫
        F.map (P.hIso n).inv := by
  apply (cancel_mono (F.map (P.hIso n).hom)).1
  simp only [Category.assoc]
  rw [← map_hIso_hom, Iso.inv_hom_id_assoc]
  rw [← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]

/-- The inverse period-two tail coordinate retains the canonical exact-functor coordinate. -/
@[reassoc]
theorem map_tailHomologyIso_inv (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (((mapFunctor F).obj P).tailHomologyIso n).inv ≫
        ((HomologicalComplex.mapHomologyFunctorIso (n + 2) F).app P.shortComplex.X₃).hom =
      ((HomologicalComplex.mapHomologyFunctorIso n F).app P.shortComplex.X₂).hom ≫
        F.map (P.tailHomologyIso n).inv := by
  apply (cancel_mono (F.map (P.tailHomologyIso n).hom)).1
  simp only [Category.assoc]
  rw [← map_tailHomologyIso_hom, Iso.inv_hom_id_assoc]
  rw [← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]

/-- Exact-functor transport preserves the actual SBI inclusion through homology coordinates. -/
@[reassoc]
theorem map_I (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    ((mapFunctor F).obj P).I n ≫
        ((HomologicalComplex.mapHomologyFunctorIso n F).app P.shortComplex.X₂).hom =
      ((HomologicalComplex.mapHomologyFunctorIso n F).app P.ordinary).hom ≫ F.map (P.I n) := by
  let φ := P.shortComplex.f
  have h := (HomologicalComplex.mapHomologyFunctorIso n F).hom.naturality φ
  change (((mapFunctor F).obj P).hIso n).hom ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) n ≫
      ((HomologicalComplex.mapHomologyFunctorIso n F).app P.shortComplex.X₂).hom =
    ((HomologicalComplex.mapHomologyFunctorIso n F).app P.ordinary).hom ≫
      F.map ((P.hIso n).hom ≫ HomologicalComplex.homologyMap φ n)
  rw [h, ← Category.assoc, map_hIso_hom, Category.assoc, ← F.map_comp]

/-- Exact-functor transport preserves the actual period-two SBI map through homology coordinates. -/
@[reassoc]
theorem map_S (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    ((mapFunctor F).obj P).S n ≫
        ((HomologicalComplex.mapHomologyFunctorIso n F).app P.shortComplex.X₂).hom =
      ((HomologicalComplex.mapHomologyFunctorIso (n + 2) F).app P.shortComplex.X₂).hom ≫
        F.map (P.S n) := by
  let φ := P.shortComplex.g
  have h := (HomologicalComplex.mapHomologyFunctorIso (n + 2) F).hom.naturality φ
  change HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) (n + 2) ≫
      (((mapFunctor F).obj P).tailHomologyIso n).hom ≫
      ((HomologicalComplex.mapHomologyFunctorIso n F).app P.shortComplex.X₂).hom =
    ((HomologicalComplex.mapHomologyFunctorIso (n + 2) F).app P.shortComplex.X₂).hom ≫
      F.map (HomologicalComplex.homologyMap φ (n + 2) ≫ (P.tailHomologyIso n).hom)
  rw [map_tailHomologyIso_hom, ← Category.assoc, h, Category.assoc, ← F.map_comp]

/-- Exact-functor transport preserves the original native connecting B map.
 The only connecting-map comparison used is the public delta_mapFunctor theorem. -/
@[reassoc]
theorem map_B (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    ((mapFunctor F).obj P).B n ≫
        ((HomologicalComplex.mapHomologyFunctorIso (n + 1) F).app P.ordinary).hom =
      ((HomologicalComplex.mapHomologyFunctorIso n F).app P.shortComplex.X₂).hom ≫
        F.map (P.B n) := by
  let e₃ := (HomologicalComplex.mapHomologyFunctorIso (n + 2) F).app P.shortComplex.X₃
  let e₁ := (HomologicalComplex.mapHomologyFunctorIso (n + 1) F).app P.shortComplex.X₁
  let δF := (P.shortExact.map_of_exact
    (F.mapHomologicalComplex (ComplexShape.down ℕ))).δ (n + 2) (n + 1) (by simp)
  let δ := P.shortExact.δ (n + 2) (n + 1) (by simp)
  have hδ : δF ≫ e₁.hom = e₃.hom ≫ F.map δ := by
    have h := P.shortExact.delta_mapFunctor F (n + 2) (n + 1) (by simp)
    have h' := congrArg (fun m => e₃.hom ≫ m) h
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h'
  change (((mapFunctor F).obj P).tailHomologyIso n).inv ≫ δF ≫
      (((mapFunctor F).obj P).hIso (n + 1)).inv ≫
      ((HomologicalComplex.mapHomologyFunctorIso (n + 1) F).app P.ordinary).hom =
    ((HomologicalComplex.mapHomologyFunctorIso n F).app P.shortComplex.X₂).hom ≫
      F.map ((P.tailHomologyIso n).inv ≫ δ ≫ (P.hIso (n + 1)).inv)
  rw [map_hIso_inv, ← Category.assoc, hδ, Category.assoc,
    ← Category.assoc, map_tailHomologyIso_inv, Category.assoc,
    ← F.map_comp, ← F.map_comp]

/-- The actual mapped presentation and coefficient image of its SBI diagram
 are canonically isomorphic. -/
def sbiMapFunctorIso (P : ConnesSBIPresentation (A := C)) :
    ((mapFunctor F).obj P).sbiDiagram ≅
      (NatSBIDiagram.mapFunctor F).obj P.sbiDiagram :=
  NatSBIDiagram.Hom.isoOfComponents
    (fun n => (HomologicalComplex.mapHomologyFunctorIso n F).app P.ordinary)
    (fun n => (HomologicalComplex.mapHomologyFunctorIso n F).app P.shortComplex.X₂)
    (map_I F P) (map_S F P) (map_B F P)

@[simp]
theorem sbi_mapFunctor_iso_hMap (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (sbiMapFunctorIso F P).hom.hMap n =
      ((HomologicalComplex.mapHomologyFunctorIso n F).app P.ordinary).hom := rfl

@[simp]
theorem sbi_mapFunctor_iso_hcMap (P : ConnesSBIPresentation (A := C)) (n : ℕ) :
    (sbiMapFunctorIso F P).hom.hcMap n =
      ((HomologicalComplex.mapHomologyFunctorIso n F).app P.shortComplex.X₂).hom := rfl

/-- Presentation morphisms preserve the canonical exact-functor SBI comparison. -/
@[reassoc]
theorem sbi_mapFunctor_iso_naturality
    {P Q : ConnesSBIPresentation (A := C)} (φ : P ⟶ Q) :
    ((mapFunctor F).map φ).toSBIHom ≫ (sbiMapFunctorIso F Q).hom =
      (sbiMapFunctorIso F P).hom ≫ (NatSBIDiagram.mapFunctor F).map φ.toSBIHom := by
  apply NatSBIDiagram.hom_ext
  · intro n
    exact (HomologicalComplex.mapHomologyFunctorIso n F).hom.naturality φ.ordinaryMap
  · intro n
    exact (HomologicalComplex.mapHomologyFunctorIso n F).hom.naturality φ.shortMap.τ₂

/-- The exact-functor SBI comparison is natural in the actual chain-level presentation. -/
def sbiMapFunctorNatIso :
    mapFunctor F ⋙ sbiDiagramFunctor (A := D) ≅
      sbiDiagramFunctor (A := C) ⋙ NatSBIDiagram.mapFunctor F :=
  NatIso.ofComponents (sbiMapFunctorIso F) (sbi_mapFunctor_iso_naturality F)

end CategoryTheory.ConnesSBIPresentation
