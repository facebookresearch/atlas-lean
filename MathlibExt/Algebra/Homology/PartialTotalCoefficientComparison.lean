/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalComplexCoefficientComparison
public import MathlibExt.Algebra.Homology.Embedding.CoefficientStupidTrunc
public import MathlibExt.Algebra.Homology.PartialTotalFunctor

/-!
# Coefficient comparison of finite partial totals

Applying additive coefficients to a first-coordinate truncation commutes
with its actual retained-cell charts. The canonical coproduct comparison
therefore gives a map from each partial total of the mapped bicomplex to
the mapped original partial total. These maps preserve every cell
inclusion, every transition, and the inclusion into the full total.

The comparison maps use no exactness or preservation hypothesis. Their
isomorphism conclusion is obtained from additive preservation of the
required finite coproducts and the existing map-total engine.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasFiniteCoproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasFiniteCoproducts D]
  (Φ : C ⥤ D) [Φ.Additive]

local instance : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteCoproducts
local instance : HasFiniteBiproducts D := HasFiniteBiproducts.of_hasFiniteCoproducts

variable (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- Coefficients commute with the actual first-coordinate stupid truncation. -/
def firstStupidTruncCoefficientIso (k : ℕ) :
    mapBicomplex Φ (K.firstStupidTrunc k) ≅ (mapBicomplex Φ K).firstStupidTrunc k :=
  HomologicalComplex.coefficientStupidTruncIso
    (Φ.mapHomologicalComplex (ComplexShape.down ℕ))
    (ComplexShape.embeddingDownNatInitialSegment k) K

/-- Totalize the structural comparison of the first-coordinate truncations. -/
def totalFirstStupidTruncCoefficientIso (k : ℕ) :
    (mapBicomplex Φ (K.firstStupidTrunc k)).total (ComplexShape.down ℕ) ≅
      (mapBicomplex Φ K).partialTotal k :=
  total.mapIso (firstStupidTruncCoefficientIso Φ K k) (ComplexShape.down ℕ) ≪≫
    eqToIso (by rfl)

/-- At a retained cell, the inverse structural comparison maps the original
inverse truncation chart through the coefficient functor. -/
@[reassoc]
theorem firstStupidTruncCoefficientIso_inv_chart
    (k : ℕ) (i : Fin (k + 1)) (q : ℕ) :
    ((mapBicomplex Φ K).stupidTruncXIso
        (ComplexShape.embeddingDownNatInitialSegment k) (show
          (ComplexShape.embeddingDownNatInitialSegment k).f i = i.1 from rfl)).inv.f q ≫
        ((firstStupidTruncCoefficientIso Φ K k).inv.f i.1).f q =
      Φ.map ((K.stupidTruncXIso
        (ComplexShape.embeddingDownNatInitialSegment k) (show
          (ComplexShape.embeddingDownNatInitialSegment k).f i = i.1 from rfl)).inv.f q) := by
  have h := HomologicalComplex.coefficientStupidTruncIso_inv_chart
    (Φ.mapHomologicalComplex (ComplexShape.down ℕ))
    (ComplexShape.embeddingDownNatInitialSegment k) K
    (show (ComplexShape.embeddingDownNatInitialSegment k).f i = i.1 from rfl)
  exact congrArg (fun f => f.f q) h

/-- Canonical coefficient comparison of a finite partial total. Its maps
come from the mapped original cell inclusions, not a supplied isomorphism. -/
def partialTotalCoefficientComparison (k : ℕ) :
    (mapBicomplex Φ K).partialTotal k ⟶
      (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).obj (K.partialTotal k) :=
  (totalFirstStupidTruncCoefficientIso Φ K k).inv ≫
    totalCoefficientComparison Φ (ComplexShape.down ℕ) (K.firstStupidTrunc k)

/-- The finite-stage comparison carries each actual retained cell to the
image of that same original partial-total cell inclusion. -/
@[reassoc]
theorem partialTotalCoefficientComparison_cell
    (k : ℕ) (i : Fin (k + 1)) (q n : ℕ) (hn : i.1 + q = n) :
    (mapBicomplex Φ K).partialTotalComponent k i q n hn ≫
        (partialTotalCoefficientComparison Φ K k).f n =
      Φ.map (K.partialTotalComponent k i q n hn) := by
  unfold partialTotalComponent
  unfold partialTotalCoefficientComparison totalFirstStupidTruncCoefficientIso
  dsimp only [total.mapIso]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change ((mapBicomplex Φ K).stupidTruncXIso
      (ComplexShape.embeddingDownNatInitialSegment k) (show
        (ComplexShape.embeddingDownNatInitialSegment k).f i = i.1 from rfl)).inv.f q ≫
      ((mapBicomplex Φ K).firstStupidTrunc k).ιTotal
        (ComplexShape.down ℕ) i.1 q n hn ≫
      (total.map (firstStupidTruncCoefficientIso Φ K k).inv
        (ComplexShape.down ℕ)).f n ≫
      totalCoefficientComparisonX Φ (ComplexShape.down ℕ) (K.firstStupidTrunc k) n =
    Φ.map (((K.stupidTruncXIso
      (ComplexShape.embeddingDownNatInitialSegment k) (show
        (ComplexShape.embeddingDownNatInitialSegment k).f i = i.1 from rfl)).inv.f q) ≫
      (K.firstStupidTrunc k).ιTotal (ComplexShape.down ℕ) i.1 q n hn)
  rw [ιTotal_map_assoc, ιTotal_totalCoefficientComparisonX,
    ← Category.assoc, firstStupidTruncCoefficientIso_inv_chart, Φ.map_comp]

/-- The finite coefficient comparison commutes with the actual inclusion
into the full total, using the same canonical total comparison. -/
@[reassoc]
theorem partialTotalCoefficientComparison_toTotal (k : ℕ) :
    (mapBicomplex Φ K).partialTotalι k ≫
        totalCoefficientComparison Φ (ComplexShape.down ℕ) K =
      partialTotalCoefficientComparison Φ K k ≫
        (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map (K.partialTotalι k) := by
  apply (mapBicomplex Φ K).partialTotal_hom_ext k
  intro i q n hn
  change (mapBicomplex Φ K).partialTotalComponent k i q n hn ≫
      ((mapBicomplex Φ K).partialTotalι k).f n ≫
        totalCoefficientComparisonX Φ (ComplexShape.down ℕ) K n =
    (mapBicomplex Φ K).partialTotalComponent k i q n hn ≫
      (partialTotalCoefficientComparison Φ K k).f n ≫ Φ.map ((K.partialTotalι k).f n)
  rw [partialTotalComponent_comp_partialTotalι_assoc, ιTotal_totalCoefficientComparisonX,
    ← Category.assoc, partialTotalCoefficientComparison_cell,
    ← Φ.map_comp, partialTotalComponent_comp_partialTotalι]

/-- Coefficients commute with transitions between the actual finite stages. -/
@[reassoc]
theorem partialTotalCoefficientComparison_transition {k l : ℕ} (hkl : k ≤ l) :
    (mapBicomplex Φ K).partialTotalMap hkl ≫ partialTotalCoefficientComparison Φ K l =
      partialTotalCoefficientComparison Φ K k ≫
        (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map (K.partialTotalMap hkl) := by
  apply (mapBicomplex Φ K).partialTotal_hom_ext k
  intro i q n hn
  change (mapBicomplex Φ K).partialTotalComponent k i q n hn ≫
      ((mapBicomplex Φ K).partialTotalMap hkl).f n ≫
        (partialTotalCoefficientComparison Φ K l).f n =
    (mapBicomplex Φ K).partialTotalComponent k i q n hn ≫
      (partialTotalCoefficientComparison Φ K k).f n ≫ Φ.map ((K.partialTotalMap hkl).f n)
  rw [partialTotalComponent_partialTotalMap_assoc, partialTotalCoefficientComparison_cell,
    ← Category.assoc, partialTotalCoefficientComparison_cell,
    ← Φ.map_comp, partialTotalComponent_partialTotalMap]

/-- The finite comparisons assemble into a map of native partial-total diagrams. -/
def partialTotalCoefficientNatTrans :
    (mapBicomplex Φ K).partialTotalFunctor ⟶
      K.partialTotalFunctor ⋙ Φ.mapHomologicalComplex (ComplexShape.down ℕ) where
  app k := partialTotalCoefficientComparison Φ K k
  naturality {k l} f := partialTotalCoefficientComparison_transition Φ K (leOfHom f)

@[simp]
theorem partialTotalCoefficientNatTrans_app (k : ℕ) :
    (partialTotalCoefficientNatTrans Φ K).app k =
      partialTotalCoefficientComparison Φ K k := rfl

variable {K}
  {L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- The finite-stage coefficient comparison is natural in the bicomplex. -/
@[reassoc]
theorem partialTotalCoefficientComparison_naturality (f : K ⟶ L) (k : ℕ) :
    (mapBicomplex Φ K).partialTotalHom ((mapBicomplexFunctor Φ).map f) k ≫
        partialTotalCoefficientComparison Φ L k =
      partialTotalCoefficientComparison Φ K k ≫
        (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map (K.partialTotalHom f k) := by
  apply (mapBicomplex Φ K).partialTotal_hom_ext k
  intro i q n hn
  change (mapBicomplex Φ K).partialTotalComponent k i q n hn ≫
      ((mapBicomplex Φ K).partialTotalHom ((mapBicomplexFunctor Φ).map f) k).f n ≫
        (partialTotalCoefficientComparison Φ L k).f n =
    (mapBicomplex Φ K).partialTotalComponent k i q n hn ≫
      (partialTotalCoefficientComparison Φ K k).f n ≫ Φ.map ((K.partialTotalHom f k).f n)
  calc
    _ = (((mapBicomplexFunctor Φ).map f).f i.1).f q ≫
        Φ.map (L.partialTotalComponent k i q n hn) := by
      rw [partialTotalComponent_naturality_assoc, partialTotalCoefficientComparison_cell]
    _ = Φ.map ((f.f i.1).f q) ≫ Φ.map (L.partialTotalComponent k i q n hn) := rfl
    _ = Φ.map ((f.f i.1).f q ≫ L.partialTotalComponent k i q n hn) :=
      (Φ.map_comp _ _).symm
    _ = Φ.map (K.partialTotalComponent k i q n hn ≫ (K.partialTotalHom f k).f n) := by
      rw [partialTotalComponent_naturality]
    _ = Φ.map (K.partialTotalComponent k i q n hn) ≫
        Φ.map ((K.partialTotalHom f k).f n) := Φ.map_comp _ _
    _ = _ := by rw [← Category.assoc, partialTotalCoefficientComparison_cell]

variable (K)

/-- Additivity earns preservation of the actual finite total-degree
coproduct required by this partial total. No exactness is involved. -/
omit [HasFiniteCoproducts D] in
theorem preservesPartialTotalFiber (k n : ℕ) :
    PreservesColimit
      (Discrete.functor ((K.firstStupidTrunc k).toGradedObject.mapObjFun
        (ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (ComplexShape.down ℕ)) n)) Φ := by
  infer_instance

/-- The finite-stage coefficient isomorphism reuses the native map-total
engine and the structural comparison of the actual truncations. -/
def partialTotalCoefficientIso (k : ℕ) :
    (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).obj (K.partialTotal k) ≅
      (mapBicomplex Φ K).partialTotal k := by
  letI : ∀ n, PreservesColimit
      (Discrete.functor ((K.firstStupidTrunc k).toGradedObject.mapObjFun
        (ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ)
          (ComplexShape.down ℕ)) n)) Φ := preservesPartialTotalFiber Φ K k
  exact mapTotalIsoOfHasTotal Φ (ComplexShape.down ℕ) (K.firstStupidTrunc k) ≪≫
    totalFirstStupidTruncCoefficientIso Φ K k

/-- The inverse is the previously defined canonical comparison map. -/
@[simp]
theorem partialTotalCoefficientIso_inv (k : ℕ) :
    (partialTotalCoefficientIso Φ K k).inv = partialTotalCoefficientComparison Φ K k := by
  change (totalFirstStupidTruncCoefficientIso Φ K k).inv ≫
      (mapTotalIsoOfHasTotal Φ (ComplexShape.down ℕ) (K.firstStupidTrunc k)).inv = _
  exact congrArg ((totalFirstStupidTruncCoefficientIso Φ K k).inv ≫ ·)
    (totalCoefficientComparison_eq_native_inv Φ (ComplexShape.down ℕ) (K.firstStupidTrunc k)).symm

/-- The canonical comparison is an isomorphism, with preservation earned
from the additive finite-biproduct structure. -/
instance isIso_partialTotalCoefficientComparison (k : ℕ) :
    IsIso (partialTotalCoefficientComparison Φ K k) := by
  rw [← partialTotalCoefficientIso_inv]
  infer_instance

/-- The forward coefficient isomorphism retains each original cell inclusion. -/
@[reassoc]
theorem partialTotalCoefficientIso_hom_cell
    (k : ℕ) (i : Fin (k + 1)) (q n : ℕ) (hn : i.1 + q = n) :
    Φ.map (K.partialTotalComponent k i q n hn) ≫
        (partialTotalCoefficientIso Φ K k).hom.f n =
      (mapBicomplex Φ K).partialTotalComponent k i q n hn := by
  let e := (HomologicalComplex.eval D (ComplexShape.down ℕ) n).mapIso
    (partialTotalCoefficientIso Φ K k)
  change Φ.map (K.partialTotalComponent k i q n hn) ≫ e.hom = _
  apply (cancel_mono e.inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change Φ.map (K.partialTotalComponent k i q n hn) =
    (mapBicomplex Φ K).partialTotalComponent k i q n hn ≫
      (partialTotalCoefficientIso Φ K k).inv.f n
  rw [partialTotalCoefficientIso_inv]
  exact (partialTotalCoefficientComparison_cell Φ K k i q n hn).symm

/-- Natural isomorphism of the complete native natural-index diagrams. -/
def partialTotalCoefficientNatIso :
    K.partialTotalFunctor ⋙ Φ.mapHomologicalComplex (ComplexShape.down ℕ) ≅
      (mapBicomplex Φ K).partialTotalFunctor := by
  have h_iso : ∀ k, IsIso ((partialTotalCoefficientNatTrans Φ K).app k) := fun k => by
    change IsIso (partialTotalCoefficientComparison Φ K k)
    infer_instance
  have : IsIso (partialTotalCoefficientNatTrans Φ K) :=
    (NatTrans.isIso_iff_isIso_app _).2 h_iso
  exact (asIso (partialTotalCoefficientNatTrans Φ K)).symm

variable {K}

/-- Forward coefficient isomorphisms are natural in bicomplex morphisms. -/
@[reassoc]
theorem partialTotalCoefficientIso_hom_naturality (f : K ⟶ L) (k : ℕ) :
    (Φ.mapHomologicalComplex (ComplexShape.down ℕ)).map (K.partialTotalHom f k) ≫
        (partialTotalCoefficientIso Φ L k).hom =
      (partialTotalCoefficientIso Φ K k).hom ≫
        (mapBicomplex Φ K).partialTotalHom ((mapBicomplexFunctor Φ).map f) k := by
  apply (cancel_mono (partialTotalCoefficientIso Φ L k).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [partialTotalCoefficientIso_inv, Category.assoc,
    partialTotalCoefficientComparison_naturality Φ f k]
  rw [← partialTotalCoefficientIso_inv, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-- The finite-stage comparison is natural over the bicomplex category. -/
def partialTotalStageCoefficientNatIso (k : ℕ) :
    partialTotalStageFunctor (C := C) k ⋙ Φ.mapHomologicalComplex (ComplexShape.down ℕ) ≅
      mapBicomplexFunctor Φ ⋙ partialTotalStageFunctor (C := D) k :=
  NatIso.ofComponents (fun K => partialTotalCoefficientIso Φ K k)
    (fun f => partialTotalCoefficientIso_hom_naturality Φ f k)

end HomologicalComplex₂
