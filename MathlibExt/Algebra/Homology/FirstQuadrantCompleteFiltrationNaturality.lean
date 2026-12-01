/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltration
public import MathlibExt.Algebra.Homology.FirstQuadrantFiltrationNaturality

/-!
# Naturality of complete horizontal filtration stages

Let C be preadditive with a zero object and finite coproducts. A morphism f:K→L of bicomplexes
of shape (down ℕ,down ℕ) induces a chain map G_i(f):G_i(K)→G_i(L) for every cut i∈ℤ∪{⊥,⊤} of the
complete horizontal filtration. This map is zero at bottom and negative finite cuts, the finite
horizontal-stage map at each nonnegative integer cut, and Tot f at top.

If ι_i^K:G_i(K)→Tot K denotes the stage inclusion, then G_i(f)≫ι_i^L=ι_i^K≫Tot f. For i≤j, the
complete transitions satisfy G_i(f)≫t^L_{i,j}=t^K_{i,j}≫G_j(f). These stage maps therefore
define a morphism between the completely filtered total complexes, with arbitrary object and
morphism universes.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section


universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasFiniteCoproducts C]
variable {K L : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ)}

/-- The map on a canonical completed stage, together with its natural square to the full total.
At finite nonnegative indices it is the partialTotalHom map transported by the existing
integer-extension charts; the bottom/negative maps are zero and the top map is Tot f. -/
noncomputable def horizontalCompleteFilteredTotalComplexMapOfBicomplexData
    (f : K ⟶ L) (i : EInt) :
    { g : K.partialTotalEIntFiltration.obj i ⟶ L.partialTotalEIntFiltration.obj i //
      g ≫ horizontalCompleteFilteredTotalToTotal L i =
        horizontalCompleteFilteredTotalToTotal K i ≫ total.map f (ComplexShape.down ℕ) } := by
  induction i using WithBotTop.rec with
  | bot =>
      refine ⟨0, ?_⟩
      change (0 : (0 : ChainComplex C ℕ) ⟶ (0 : ChainComplex C ℕ)) ≫ 0 =
        0 ≫ total.map f (ComplexShape.down ℕ)
      simp only [zero_comp, comp_zero]
  | coe a =>
      by_cases ha : 0 ≤ a
      · let eK := CategoryTheory.Functor.nonnegativeIntObjIso K.partialTotalFunctor a ha
        let eL := CategoryTheory.Functor.nonnegativeIntObjIso L.partialTotalFunctor a ha
        refine ⟨eK.hom ≫ K.partialTotalHom f a.toNat ≫ eL.inv, ?_⟩
        change (eK.hom ≫ K.partialTotalHom f a.toNat ≫ eL.inv) ≫
            (eL.hom ≫ L.partialTotalι a.toNat) =
          (eK.hom ≫ K.partialTotalι a.toNat) ≫ total.map f (ComplexShape.down ℕ)
        simp only [Category.assoc, Iso.inv_hom_id_assoc, K.partialTotalHom_ι_naturality]
      · refine ⟨0, ?_⟩
        change 0 ≫ CategoryTheory.Functor.nonnegativeIntToTopMap L.partialTotalFunctor
            (L.total (ComplexShape.down ℕ)) L.partialTotalToTotal a =
          CategoryTheory.Functor.nonnegativeIntToTopMap K.partialTotalFunctor
            (K.total (ComplexShape.down ℕ)) K.partialTotalToTotal a ≫
            total.map f (ComplexShape.down ℕ)
        rw [CategoryTheory.Functor.nonnegativeIntToTopMap_of_neg _ _ _ a (by omega),
          zero_comp, zero_comp]
  | top =>
      refine ⟨total.map f (ComplexShape.down ℕ), ?_⟩
      change total.map f (ComplexShape.down ℕ) ≫ 𝟙 _ =
        𝟙 _ ≫ total.map f (ComplexShape.down ℕ)
      simp only [Category.comp_id, Category.id_comp]

/-- For a morphism f:K→L of bicomplexes of shape (down ℕ,down ℕ) in a preadditive category with a
zero object and finite coproducts, and a cut i∈ℤ∪{⊥,⊤}, this is the induced chain map
G_i(f):G_i(K)→G_i(L). It is the zero map at bottom and negative finite cuts, the finite
horizontal-stage map at nonnegative integer cuts, and Tot f at top. -/
noncomputable def horizontalCompleteFilteredTotalComplexMapOfBicomplex
    (f : K ⟶ L) (i : EInt) :
    K.partialTotalEIntFiltration.obj i ⟶
      L.partialTotalEIntFiltration.obj i :=
  (horizontalCompleteFilteredTotalComplexMapOfBicomplexData f i).1

/-- Let C be preadditive with a zero object and finite coproducts, f:K→L a first-quadrant bicomplex
morphism, and i∈ℤ∪{⊥,⊤}. With G_i(f) the induced complete-stage chain map and ι_i^K:G_i(K)→Tot
K, ι_i^L:G_i(L)→Tot L the inclusions, G_i(f)≫ι_i^L=ι_i^K≫Tot f. -/
@[reassoc (attr := simp)]
theorem horizontalCompleteFilteredTotalComplexMapOfBicomplex_toTotal
    (f : K ⟶ L) (i : EInt) :
    horizontalCompleteFilteredTotalComplexMapOfBicomplex f i ≫
        horizontalCompleteFilteredTotalToTotal L i =
      horizontalCompleteFilteredTotalToTotal K i ≫
        total.map f (ComplexShape.down ℕ) :=
  (horizontalCompleteFilteredTotalComplexMapOfBicomplexData f i).2

/-- For a first-quadrant bicomplex morphism f:K→L in a preadditive category with a zero object and
finite coproducts, let i≤j in ℤ∪{⊥,⊤}. The complete-stage maps and transitions satisfy
G_i(f)≫t^L_{i,j}=t^K_{i,j}≫G_j(f), as maps G_i(K)→G_j(L). The equality includes zero bottom and
negative stages and the top total complex. -/
theorem horizontalCompleteFilteredTotalComplexMapOfBicomplex_naturality
    (f : K ⟶ L) {i j : EInt} (h : i ≤ j) :
    horizontalCompleteFilteredTotalComplexMapOfBicomplex f i ≫
        L.partialTotalEIntFiltration.map (homOfLE h) =
      K.partialTotalEIntFiltration.map (homOfLE h) ≫
        horizontalCompleteFilteredTotalComplexMapOfBicomplex f j := by
  apply (cancel_mono
    (horizontalCompleteFilteredTotalToTotal L j)).1
  calc
    (horizontalCompleteFilteredTotalComplexMapOfBicomplex f i ≫
          L.partialTotalEIntFiltration.map (homOfLE h)) ≫
        horizontalCompleteFilteredTotalToTotal L j =
      horizontalCompleteFilteredTotalComplexMapOfBicomplex f i ≫
        (L.partialTotalEIntFiltration.map (homOfLE h) ≫
          horizontalCompleteFilteredTotalToTotal L j) :=
      Category.assoc _ _ _
    _ = horizontalCompleteFilteredTotalComplexMapOfBicomplex f i ≫
        horizontalCompleteFilteredTotalToTotal L i := by
      rw [horizontalCompleteFilteredTotalMap_toTotal]
    _ = horizontalCompleteFilteredTotalToTotal K i ≫
        total.map f (ComplexShape.down ℕ) :=
      horizontalCompleteFilteredTotalComplexMapOfBicomplex_toTotal f i
    _ = (K.partialTotalEIntFiltration.map (homOfLE h) ≫
          horizontalCompleteFilteredTotalToTotal K j) ≫
        total.map f (ComplexShape.down ℕ) := by
      rw [horizontalCompleteFilteredTotalMap_toTotal]
    _ = K.partialTotalEIntFiltration.map (homOfLE h) ≫
        (horizontalCompleteFilteredTotalToTotal K j ≫
          total.map f (ComplexShape.down ℕ)) :=
      Category.assoc _ _ _
    _ = K.partialTotalEIntFiltration.map (homOfLE h) ≫
        (horizontalCompleteFilteredTotalComplexMapOfBicomplex f j ≫
          horizontalCompleteFilteredTotalToTotal L j) := by
      rw [horizontalCompleteFilteredTotalComplexMapOfBicomplex_toTotal]
    _ = (K.partialTotalEIntFiltration.map (homOfLE h) ≫
          horizontalCompleteFilteredTotalComplexMapOfBicomplex f j) ≫
        horizontalCompleteFilteredTotalToTotal L j :=
      (Category.assoc _ _ _).symm

/-- Let C be preadditive with a zero object and finite coproducts and K a bicomplex of shape (down
ℕ,down ℕ). This filtered object consists of the chain complex Tot K and its increasing
horizontal filtration indexed by ℤ∪{⊥,⊤}. Bottom and negative finite stages are zero, the
nonnegative finite stage a is G^fin_a(K), and the top stage is Tot K; all stages have their
canonical monic inclusions into Tot K. -/
noncomputable def horizontalCompleteTotalFilteredObject
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ)
      (ComplexShape.down ℕ)) :
    CategoryTheory.FilteredObject (ChainComplex C ℕ) EInt where
  X := K.total (ComplexShape.down ℕ)
  filtration := horizontalCompleteTotalFiltration K

/-- For a morphism f:K→L of first-quadrant bicomplexes in a preadditive category with a zero object
and finite coproducts, this filtered-object morphism has underlying chain map Tot f and stage
components G_i(f):G_i(K)→G_i(L) for i∈ℤ∪{⊥,⊤}. The stage maps commute with transitions and
satisfy G_i(f)≫ι_i^L=ι_i^K≫Tot f, so they preserve the complete horizontal filtrations. -/
noncomputable def horizontalCompleteTotalFilteredObjectMap (f : K ⟶ L) :
    horizontalCompleteTotalFilteredObject K ⟶
      horizontalCompleteTotalFilteredObject L :=
  CategoryTheory.FilteredObject.homMk
    (total.map f (ComplexShape.down ℕ))
    (horizontalCompleteFilteredTotalComplexMapOfBicomplex f)
    (horizontalCompleteFilteredTotalComplexMapOfBicomplex_toTotal f)

@[simp]
theorem horizontalCompleteTotalFilteredObjectMap_hom (f : K ⟶ L) :
    (horizontalCompleteTotalFilteredObjectMap f).hom =
      total.map f (ComplexShape.down ℕ) :=
  rfl

@[simp]
theorem horizontalCompleteTotalFilteredObjectMap_natTrans_app
    (f : K ⟶ L) (i : EInt) :
    (horizontalCompleteTotalFilteredObjectMap f).natTrans.app i =
      horizontalCompleteFilteredTotalComplexMapOfBicomplex f i :=
  rfl

end HomologicalComplex₂

end
