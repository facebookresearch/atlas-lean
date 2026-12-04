/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.BarUnitErase
public import MathlibExt.AlgebraicTopology.ModelCategory.OriginalBarTensorPowerLatching

/-!
# The original unit cube and the genuine bar latching arrow

The original subset cube of monoid-unit maps is compared with the actual
proper retained-cut diagram of the original two-sided bar. The comparison
is constructed from the literal ordered unit erasure and the tensor-monad
power comparison. Every original cube map is retained: its naturality is
proved by the actual top-leg computation and the genuine splitting of the
original ordinal quotient in the simplicial bar.

The resulting Arrow isomorphism preserves every original cut leg and the
degree-zero case. It assumes ordinary colimits only, and supplies no unit
cofibrancy, symmetry, Reedy cofibrancy or weak-equivalence conclusion.
-/

noncomputable section
@[expose] public section

set_option autoImplicit false

universe u₁ u₂ u₃ v₁ v₂ v₃

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped CategoryTheory.MonObj Simplicial

namespace CategoryTheory.Monad.OriginalUnitCubeBarLatching

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]

open BarTensorPowerWords
open SimplexCategory.RezkSharpDegeneracy
open SimplexCategory.RezkSharpDegeneracy.CanonicalWord
open SimplicialObject.RezkOrderedCutColimit

abbrev CutIndex (n : ℕ) := OriginalBarTensorPowerLatching.CutIndex n

/-- Retain both complete original coefficient functors around the actual tensor. -/
def coefficientFunctor (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) : C ⥤ (E ⥤ D) :=
  tensoringLeft C ⋙ (Functor.whiskeringLeft E C C).obj L.functor ⋙
    (Functor.whiskeringRight E C D).obj R.functor

/-- The actual original cube tensors the original monoid unit in every varying slot. -/
abbrev unitCube (M : C) [MonObj M] (n : ℕ) : FiniteCube.Index n ⥤ C :=
  FiniteCube.tensorCube (fun _ : Fin n => η[M])

/-- The original proper retained-cut labels enter the same original subset cube. -/
def cutToCube (n : ℕ) : CutIndex n ⥤ FiniteCube.Index n where
  obj S := S.1
  map f := homOfLE (leOfHom f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The full original coefficient-valued unit cube, at the original proper cuts. -/
def diagram (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) : CutIndex n ⥤ (E ⥤ D) :=
  cutToCube n ⋙ unitCube M n ⋙ coefficientFunctor M R L

/-- The genuine power comparison, typed at the complete coefficient functor and bar degree. -/
def powerCarrier (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) :
    (coefficientFunctor M R L).obj (BarUnitErase.power M n) ≅
      (twoSidedBar (tensorMonad M) R L).obj (op ⦋n⦌) :=
  carrierIso M R L n

/-- The complete original tensor erasure and power comparison at every original cut. -/
def vertexIso (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) {n : ℕ} (S : CutIndex n) :
    (diagram M R L n).obj S ≅
      (twoSidedBar (tensorMonad M) R L).obj (op ⦋S.1.card⦌) :=
  (coefficientFunctor M R L).mapIso (BarUnitErase.eraseIso M S.1) ≪≫
    powerCarrier M R L S.1.card

/-- The original complete cube vertex is compared with the same original bar degree. -/
def terminalIso (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) :
    (coefficientFunctor M R L).obj ((unitCube M n).obj Finset.univ) ≅
      (twoSidedBar (tensorMonad M) R L).obj (op ⦋n⦌) :=
  (coefficientFunctor M R L).mapIso
    (eqToIso (FiniteCube.tensorCube_obj_univ (fun _ : Fin n => η[M]))) ≪≫
      powerCarrier M R L n

/-- The actual complete original cube leg at the original retained-cut label. -/
def topLeg (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) {n : ℕ} (S : CutIndex n) :
    (diagram M R L n).obj S ⟶
      (coefficientFunctor M R L).obj ((unitCube M n).obj Finset.univ) :=
  (coefficientFunctor M R L).map
    ((unitCube M n).map (homOfLE (Finset.subset_univ S.1)))

/-- Original unit slots and original coefficient maps give the whole bar quotient leg. -/
@[reassoc]
theorem topLeg_comparison (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) {n : ℕ} (S : CutIndex n) :
    topLeg M R L S ≫ (terminalIso M R L n).hom =
      (vertexIso M R L S).hom ≫
        (twoSidedBar (tensorMonad M) R L).map (cutQuotient S.1).op := by
  let K : C ⥤ (E ⥤ D) := coefficientFunctor M R L
  let F : FiniteCube.Index n ⥤ C := unitCube M n
  let P : C := BarUnitErase.power M S.1.card
  let N : C := BarUnitErase.power M n
  let a : F.obj S.1 ⟶ F.obj Finset.univ := F.map (homOfLE (Finset.subset_univ S.1))
  let c : F.obj Finset.univ ⟶ N :=
    eqToHom (FiniteCube.tensorCube_obj_univ (fun _ : Fin n => η[M]))
  let e : F.obj S.1 ⟶ P := (BarUnitErase.eraseIso M S.1).hom
  let f : P ⟶ N := CategoryTheory.Monad.BarCutPowerRecursion.fill M S.1
  let eS : K.obj P ≅ (twoSidedBar (tensorMonad M) R L).obj (op ⦋S.1.card⦌) :=
    powerCarrier M R L S.1.card
  let eN : K.obj N ≅ (twoSidedBar (tensorMonad M) R L).obj (op ⦋n⦌) :=
    powerCarrier M R L n
  let b : (twoSidedBar (tensorMonad M) R L).obj (op ⦋S.1.card⦌) ⟶
      (twoSidedBar (tensorMonad M) R L).obj (op ⦋n⦌) :=
    (twoSidedBar (tensorMonad M) R L).map (cutQuotient S.1).op
  have hraw : a ≫ c = e ≫ f := BarUnitErase.unitCubeTopMap_eq_word M S.1
  have hmapped : K.map a ≫ K.map c = K.map e ≫ K.map f :=
    (K.map_comp a c).symm.trans ((congrArg K.map hraw).trans (K.map_comp e f))
  have hw := wordTransformation_bar M R L (ofCut S.1)
  rw [ofCut_toSimplex] at hw
  have hf : K.map f = wordTransformation M R L (ofCut S.1) := by
    ext x
    rfl
  have hword : K.map f ≫ eN.hom = eS.hom ≫ b := by
    rw [hf]
    exact hw
  have hterminal : (terminalIso M R L n).hom = K.map c ≫ eN.hom := by
    exact Iso.trans_hom _ _
  have hvertex : (vertexIso M R L S).hom = K.map e ≫ eS.hom := by
    exact Iso.trans_hom _ _
  rw [hterminal, hvertex]
  change K.map a ≫ (K.map c ≫ eN.hom) = (K.map e ≫ eS.hom) ≫ b
  exact (Category.assoc (K.map a) (K.map c) eN.hom).symm.trans
    ((congrArg (fun g : K.obj (F.obj S.1) ⟶ K.obj N => g ≫ eN.hom) hmapped).trans
      ((Category.assoc (K.map e) (K.map f) eN.hom).trans
        ((congrArg (fun g : K.obj P ⟶ (twoSidedBar (tensorMonad M) R L).obj (op ⦋n⦌) =>
          K.map e ≫ g) hword).trans (Category.assoc (K.map e) eS.hom b).symm)))

/-- The original ordinal epi gives its actual bar map a specified retraction. -/
theorem quotientMap_mono (B : SimplicialObject (E ⥤ D)) {n : ℕ}
    (S : Finset (Fin n)) : Mono (B.map (cutQuotient S).op) := by
  let q : ⦋n⦌ ⟶ ⦋S.card⦌ := cutQuotient S
  let _ : Epi q := cutQuotient_epi S
  let _ : IsSplitEpi q := CategoryTheory.isSplitEpi_of_epi q
  have h : B.map q.op ≫ B.map (section_ q).op = 𝟙 (B.obj (op ⦋S.card⦌)) := by
    calc
      B.map q.op ≫ B.map (section_ q).op = B.map (q.op ≫ (section_ q).op) :=
        (B.map_comp _ _).symm
      _ = 𝟙 _ := by
        change B.map ((section_ q ≫ q).op) = _
        rw [IsSplitEpi.id q]
        exact B.map_id _
  let _ : IsSplitMono (B.map q.op) := IsSplitMono.mk' ⟨B.map (section_ q).op, h⟩
  infer_instance

/-- The actual original unit-cube maps compose with their original top legs. -/
@[reassoc]
theorem diagram_topLeg (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) {n : ℕ} {S U : CutIndex n} (f : S ⟶ U) :
    (diagram M R L n).map f ≫ topLeg M R L U = topLeg M R L S := by
  let K : C ⥤ (E ⥤ D) := coefficientFunctor M R L
  let F : FiniteCube.Index n ⥤ C := unitCube M n
  change K.map (F.map (homOfLE (leOfHom f))) ≫
    K.map (F.map (homOfLE (Finset.subset_univ U.1))) =
      K.map (F.map (homOfLE (Finset.subset_univ S.1)))
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (fun g => K.map (F.map g))
  exact Subsingleton.elim _ _

/-- Every original subset-cube morphism is the corresponding original bar cut morphism. -/
def diagramIso (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) :
    diagram M R L n ≅
      SimplicialObject.RezkOrderedCuts.diagram (twoSidedBar (tensorMonad M) R L) n :=
  NatIso.ofComponents (fun S =>
    (show (diagram M R L n).obj S ≅
      (SimplicialObject.RezkOrderedCuts.diagram (twoSidedBar (tensorMonad M) R L) n).obj S from
        vertexIso M R L S)) (by
    intro S U f
    let F := diagram M R L n
    let B : SimplicialObject (E ⥤ D) := twoSidedBar (tensorMonad M) R L
    let G := SimplicialObject.RezkOrderedCuts.diagram B n
    let eS : F.obj S ≅ G.obj S := vertexIso M R L S
    let eU : F.obj U ≅ G.obj U := vertexIso M R L U
    let N := (coefficientFunctor M R L).obj ((unitCube M n).obj Finset.univ)
    let eN : N ≅ B.obj (op ⦋n⦌) := terminalIso M R L n
    let a : F.obj S ⟶ F.obj U := F.map f
    let tU : F.obj U ⟶ N := topLeg M R L U
    let tS : F.obj S ⟶ N := topLeg M R L S
    let bU : G.obj U ⟶ B.obj (op ⦋n⦌) := B.map (cutQuotient U.1).op
    let bS : G.obj S ⟶ B.obj (op ⦋n⦌) := B.map (cutQuotient S.1).op
    let g : G.obj S ⟶ G.obj U := G.map f
    have hU : tU ≫ eN.hom = eU.hom ≫ bU := topLeg_comparison M R L U
    have hS : tS ≫ eN.hom = eS.hom ≫ bS := topLeg_comparison M R L S
    have hT : a ≫ tU = tS := diagram_topLeg M R L f
    have hB : g ≫ bU = bS := SimplicialObject.RezkOrderedCuts.diagram_degeneracy_triangle B n f
    let _ : Mono bU := quotientMap_mono B U.1
    apply (cancel_mono bU).mp
    change (a ≫ eU.hom) ≫ bU = (eS.hom ≫ g) ≫ bU
    have hleft : (a ≫ eU.hom) ≫ bU = eS.hom ≫ bS :=
      (Category.assoc a eU.hom bU).trans
        ((congrArg (fun k : F.obj U ⟶ B.obj (op ⦋n⦌) => a ≫ k) hU.symm).trans
          ((Category.assoc a tU eN.hom).symm.trans
            ((congrArg (fun k : F.obj S ⟶ N => k ≫ eN.hom) hT).trans hS)))
    have hright : (eS.hom ≫ g) ≫ bU = eS.hom ≫ bS :=
      (Category.assoc eS.hom g bU).trans
        (congrArg (fun k : G.obj S ⟶ B.obj (op ⦋n⦌) => eS.hom ≫ k) hB)
    exact hleft.trans hright.symm)

/-- The actual full-cube top legs form the original cube-boundary cocone. -/
def cocone (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) : Cocone (diagram M R L n) where
  pt := (coefficientFunctor M R L).obj ((unitCube M n).obj Finset.univ)
  ι := { app := topLeg M R L
         naturality := by
           intro S U f
           change (diagram M R L n).map f ≫ topLeg M R L U =
             topLeg M R L S ≫ 𝟙 ((coefficientFunctor M R L).obj ((unitCube M n).obj Finset.univ))
           rw [Category.comp_id]
           exact diagram_topLeg M R L f }

/-- The original coefficient-valued unit-cube boundary arrow descends those same original legs. -/
def boundaryMap (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) [HasColimit (diagram M R L n)] :
    colimit (diagram M R L n) ⟶ (cocone M R L n).pt :=
  colimit.desc _ (cocone M R L n)

/-- Every original cut leg is preserved by the actual boundary descent. -/
@[reassoc]
theorem boundaryMap_ι (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) [HasColimit (diagram M R L n)]
    (S : CutIndex n) :
    colimit.ι (diagram M R L n) S ≫ boundaryMap M R L n = topLeg M R L S :=
  colimit.ι_desc (cocone M R L n) S

/-- The whole original unit-cube boundary arrow is the genuine native bar
latching arrow under the constructed comparisons, including degree zero. -/
def latchingArrowIso (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) [HasColimit (diagram M R L n)]
    [HasColimit (SimplicialObject.RezkOrderedCuts.diagram (twoSidedBar (tensorMonad M) R L) n)]
    [HasColimitsOfShape (SimplicialObject.latchingIndex n) (E ⥤ D)] :
    Arrow.mk (boundaryMap M R L n) ≅
      Arrow.mk (SimplicialObject.latchingMap (twoSidedBar (tensorMonad M) R L) n) :=
  Arrow.isoMk
    (HasColimit.isoOfNatIso (diagramIso M R L n) ≪≫
      quotientColimitIso (twoSidedBar (tensorMonad M) R L) n)
    (terminalIso M R L n) (by
      rw [Iso.trans_hom]
      change ((HasColimit.isoOfNatIso (diagramIso M R L n)).hom ≫
          (quotientColimitIso (twoSidedBar (tensorMonad M) R L) n).hom) ≫
            SimplicialObject.latchingMap (twoSidedBar (tensorMonad M) R L) n =
        boundaryMap M R L n ≫ (terminalIso M R L n).hom
      rw [Category.assoc, quotientColimitIso_latchingMap]
      let F := diagram M R L n
      let B : SimplicialObject (E ⥤ D) := twoSidedBar (tensorMonad M) R L
      let G := SimplicialObject.RezkOrderedCuts.diagram B n
      let c : colimit F ≅ colimit G := HasColimit.isoOfNatIso (diagramIso M R L n)
      let N := (coefficientFunctor M R L).obj ((unitCube M n).obj Finset.univ)
      let eN : N ≅ B.obj (op ⦋n⦌) := terminalIso M R L n
      let q : colimit G ⟶ B.obj (op ⦋n⦌) := quotientLatchingMap B n
      let b : colimit F ⟶ N := boundaryMap M R L n
      change c.hom ≫ q = b ≫ eN.hom
      apply colimit.hom_ext
      intro S
      let eS : F.obj S ≅ G.obj S := (diagramIso M R L n).app S
      let tS : F.obj S ⟶ N := topLeg M R L S
      let qS : G.obj S ⟶ B.obj (op ⦋n⦌) := B.map (cutQuotient S.1).op
      have hι : colimit.ι F S ≫ c.hom = eS.hom ≫ colimit.ι G S :=
        HasColimit.ι_isoOfNatIso_hom (diagramIso M R L n) S
      have hq : colimit.ι G S ≫ q = qS := quotientLatchingMap_ι B n S
      have hb : colimit.ι F S ≫ b = tS := boundaryMap_ι M R L n S
      have htop : tS ≫ eN.hom = eS.hom ≫ qS := topLeg_comparison M R L S
      have hleft : colimit.ι F S ≫ (c.hom ≫ q) = eS.hom ≫ qS :=
        (Category.assoc (colimit.ι F S) c.hom q).symm.trans
          ((congrArg (fun k : F.obj S ⟶ colimit G => k ≫ q) hι).trans
            ((Category.assoc eS.hom (colimit.ι G S) q).trans
              (congrArg (fun k : G.obj S ⟶ B.obj (op ⦋n⦌) => eS.hom ≫ k) hq)))
      have hright : colimit.ι F S ≫ (b ≫ eN.hom) = tS ≫ eN.hom :=
        (Category.assoc (colimit.ι F S) b eN.hom).symm.trans
          (congrArg (fun k : F.obj S ⟶ N => k ≫ eN.hom) hb)
      exact hleft.trans (htop.symm.trans hright.symm))

end CategoryTheory.Monad.OriginalUnitCubeBarLatching
