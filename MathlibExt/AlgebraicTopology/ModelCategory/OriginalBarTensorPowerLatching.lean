/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarTensorPowerWords
public import MathlibExt.CategoryTheory.Monad.BarRetainedCutWords
public import MathlibExt.AlgebraicTopology.SimplexCategory.OrderedCutNativeLatchingColimit

/-!
# Full original bar latching arrows in ordered tensor-power coordinates

The constructed tensor-power comparison transports the original retained-cut
diagram, including every original cut-factor map. Its maps are proved to be
the literal tensor words of original unit insertions. The cut legs and their
colimit descent are compared with the genuine native bar latching arrow.
The empty degree uses the same construction and the same original coefficients.

The source hypotheses are ordinary colimit existence and the original monoid
and module data. No diagram isomorphism, Reedy cofibrancy, latching cofibration,
weak augmentation, unit cofibrancy or model structure is supplied or concluded.
The separate comparison with the original subset tensor cube is still required
before using a cube cofibration theorem.
-/

noncomputable section
@[expose] public section

set_option autoImplicit false

universe u₁ u₂ u₃ v₁ v₂ v₃

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped CategoryTheory.MonObj Simplicial

namespace CategoryTheory.Monad.OriginalBarTensorPowerLatching

/-- Explicit categorical cancellation, with all endpoints fixed before composing equations. -/
private theorem cancelCarrierSuffix {A : Type u₁} [Category.{v₁} A]
    {W X Y Z : A} (a : W ⟶ X) (f : X ⟶ Y) (e : Z ≅ Y) :
    (a ≫ f ≫ e.inv) ≫ e.hom = a ≫ f := by
  have hinner : (f ≫ e.inv) ≫ e.hom = f :=
    (Category.assoc f e.inv e.hom).trans
      ((congrArg (fun g : Y ⟶ Y => f ≫ g) e.inv_hom_id).trans (Category.comp_id f))
  exact (Category.assoc a (f ≫ e.inv) e.hom).trans
    (congrArg (fun g : X ⟶ Y => a ≫ g) hinner)

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]

open BarTensorPowerWords BarRetainedCutWords
open SimplexCategory.RezkSharpDegeneracy
open SimplicialObject.RezkOrderedCutColimit

/-- The unchanged original retained-cut index, including all proper subsets. -/
abbrev CutIndex (n : ℕ) := SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))

/-- The genuine original bar cut diagram, retaining every actual factor map. -/
abbrev originalDiagram (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) : CutIndex n ⥤ (E ⥤ D) :=
  SimplicialObject.RezkOrderedCuts.diagram (twoSidedBar (tensorMonad M) R L) n

/-- The already constructed carrier comparison, typed at the exact original cut-diagram object. -/
def vertexCarrier (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) {n : ℕ} (S : CutIndex n) :
    powerBarObj M R L S.1.card ≅ (originalDiagram M R L n).obj S :=
  carrierIso M R L S.1.card

/-- The same carrier comparison, typed at the exact original simplicial degree. -/
private def terminalCarrier (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) :
    powerBarObj M R L n ≅ (twoSidedBar (tensorMonad M) R L).obj (op ⦋n⦌) :=
  carrierIso M R L n

/-- The original cut diagram in the constructed ordered tensor-power coordinates. -/
def diagram (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) : CutIndex n ⥤ (E ⥤ D) where
  obj S := powerBarObj M R L S.1.card
  map {S U} f := (vertexCarrier M R L S).hom ≫
    (originalDiagram M R L n).map f ≫ (vertexCarrier M R L U).inv
  map_id S := by
    let e := vertexCarrier M R L S
    change e.hom ≫ (originalDiagram M R L n).map (𝟙 S) ≫ e.inv = 𝟙 _
    rw [(originalDiagram M R L n).map_id S, Category.id_comp]
    exact e.hom_inv_id
  map_comp {S U V} f g := by
    let eS := vertexCarrier M R L S
    let eU := vertexCarrier M R L U
    let eV := vertexCarrier M R L V
    change eS.hom ≫ (originalDiagram M R L n).map (f ≫ g) ≫ eV.inv =
      (eS.hom ≫ (originalDiagram M R L n).map f ≫ eU.inv) ≫
        (eU.hom ≫ (originalDiagram M R L n).map g ≫ eV.inv)
    rw [(originalDiagram M R L n).map_comp f g]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The full constructed diagram comparison, with its original maps retained. -/
def diagramIso (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) :
    diagram M R L n ≅ originalDiagram M R L n :=
  NatIso.ofComponents (vertexCarrier M R L) (by
    intro S U f
    let eS := vertexCarrier M R L S
    let eU := vertexCarrier M R L U
    change (eS.hom ≫ (originalDiagram M R L n).map f ≫ eU.inv) ≫ eU.hom =
      eS.hom ≫ (originalDiagram M R L n).map f
    exact cancelCarrierSuffix eS.hom ((originalDiagram M R L n).map f) eU)

/-- Every actual original cut-factor map is the full tensor word of unit
insertions computed from that same factor, with no replacement of its index. -/
theorem diagram_map_word (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) {n : ℕ} {S U : CutIndex n} (f : S ⟶ U) :
    let _ : Epi (cutFactor S.1 U.1) :=
      cutFactor_epi S.1 U.1 (cutFactor S.1 U.1)
        (cutFactor_triangle S.1 U.1 (leOfHom f))
    (diagram M R L n).map f =
      wordTransformation M R L (SimplexCategory.EpiDegeneracyWord.ofEpi (cutFactor S.1 U.1)) := by
  let _ : Epi (cutFactor S.1 U.1) :=
    cutFactor_epi S.1 U.1 (cutFactor S.1 U.1)
      (cutFactor_triangle S.1 U.1 (leOfHom f))
  let eS := vertexCarrier M R L S
  let eU := vertexCarrier M R L U
  let w := SimplexCategory.EpiDegeneracyWord.ofEpi (cutFactor S.1 U.1)
  have h := wordTransformation_bar M R L w
  rw [SimplexCategory.EpiDegeneracyWord.toSimplex_ofEpi] at h
  have hw : wordTransformation M R L w ≫ eU.hom =
      eS.hom ≫ (originalDiagram M R L n).map f := h
  apply (cancel_mono eU.hom).mp
  change (eS.hom ≫ (originalDiagram M R L n).map f ≫ eU.inv) ≫ eU.hom =
    wordTransformation M R L w ≫ eU.hom
  exact (cancelCarrierSuffix eS.hom ((originalDiagram M R L n).map f) eU).trans hw.symm

/-- The original quotient cut leg in ordered power coordinates. -/
def leg (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) {n : ℕ} (S : CutIndex n) :
    powerBarObj M R L S.1.card ⟶ powerBarObj M R L n :=
  wordTransformation M R L (cutWord S.1)

/-- The full leg comparison retains the original quotient map itself. -/
@[reassoc]
theorem leg_comparison (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) {n : ℕ} (S : CutIndex n) :
    leg M R L S ≫ (carrierIso M R L n).hom =
      (carrierIso M R L S.1.card).hom ≫
        (twoSidedBar (tensorMonad M) R L).map (cutQuotient S.1).op := by
  have h := wordTransformation_bar M R L (cutWord S.1)
  rw [cutWord_toSimplex] at h
  exact h

/-- The literal original unit-word cut legs form a cocone. -/
def cocone (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) : Cocone (diagram M R L n) where
  pt := powerBarObj M R L n
  ι :=
    { app := leg M R L
      naturality := by
        intro S U f
        change (diagram M R L n).map f ≫ leg M R L U =
          leg M R L S ≫ 𝟙 (powerBarObj M R L n)
        rw [Category.comp_id]
        let B : SimplicialObject (E ⥤ D) := twoSidedBar (tensorMonad M) R L
        let eS := vertexCarrier M R L S
        let eU := vertexCarrier M R L U
        let eN := terminalCarrier M R L n
        have hU : leg M R L U ≫ eN.hom = eU.hom ≫ B.map (cutQuotient U.1).op :=
          leg_comparison M R L U
        have hS : leg M R L S ≫ eN.hom = eS.hom ≫ B.map (cutQuotient S.1).op :=
          leg_comparison M R L S
        have hD : (diagram M R L n).map f ≫ eU.hom =
            eS.hom ≫ (originalDiagram M R L n).map f :=
          (diagramIso M R L n).hom.naturality f
        have hB : (originalDiagram M R L n).map f ≫ B.map (cutQuotient U.1).op =
            B.map (cutQuotient S.1).op :=
          SimplicialObject.RezkOrderedCuts.diagram_degeneracy_triangle B n f
        let d : powerBarObj M R L S.1.card ⟶ powerBarObj M R L U.1.card :=
          (diagram M R L n).map f
        let lU : powerBarObj M R L U.1.card ⟶ powerBarObj M R L n := leg M R L U
        let lS : powerBarObj M R L S.1.card ⟶ powerBarObj M R L n := leg M R L S
        let bU : (originalDiagram M R L n).obj U ⟶ B.obj (op ⦋n⦌) :=
          B.map (cutQuotient U.1).op
        let bS : (originalDiagram M R L n).obj S ⟶ B.obj (op ⦋n⦌) :=
          B.map (cutQuotient S.1).op
        let bF : (originalDiagram M R L n).obj S ⟶ (originalDiagram M R L n).obj U :=
          (originalDiagram M R L n).map f
        have hU' : lU ≫ eN.hom = eU.hom ≫ bU := hU
        have hD' : d ≫ eU.hom = eS.hom ≫ bF := hD
        have hB' : bF ≫ bU = bS := hB
        have hS' : lS ≫ eN.hom = eS.hom ≫ bS := hS
        apply (cancel_mono eN.hom).mp
        change (d ≫ lU) ≫ eN.hom = lS ≫ eN.hom
        have h1 : (d ≫ lU) ≫ eN.hom = d ≫ (eU.hom ≫ bU) :=
          (Category.assoc d lU eN.hom).trans
            (congrArg (fun g : powerBarObj M R L U.1.card ⟶ B.obj (op ⦋n⦌) => d ≫ g) hU')
        have h2 : d ≫ (eU.hom ≫ bU) = (eS.hom ≫ bF) ≫ bU :=
          (Category.assoc d eU.hom bU).symm.trans
            (congrArg (fun g : powerBarObj M R L S.1.card ⟶
              (originalDiagram M R L n).obj U => g ≫ bU) hD')
        have h3 : (eS.hom ≫ bF) ≫ bU = eS.hom ≫ bS :=
          (Category.assoc eS.hom bF bU).trans
            (congrArg (fun g : (originalDiagram M R L n).obj S ⟶ B.obj (op ⦋n⦌) =>
              eS.hom ≫ g) hB')
        exact h1.trans (h2.trans (h3.trans hS'.symm)) }

/-- The actual power-coordinate latching arrow descends the original unit-word legs. -/
def latchingMap (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) [HasColimit (diagram M R L n)] :
    colimit (diagram M R L n) ⟶ powerBarObj M R L n :=
  colimit.desc _ (cocone M R L n)

/-- Every original unit-word leg is retained by the actual latching descent. -/
@[reassoc]
theorem latchingMap_ι (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) [HasColimit (diagram M R L n)]
    (S : CutIndex n) :
    colimit.ι (diagram M R L n) S ≫ latchingMap M R L n = leg M R L S :=
  colimit.ι_desc (cocone M R L n) S

/-- The constructed full diagram comparison induces its ordinary colimit Iso. -/
def colimitIso (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) [HasColimit (diagram M R L n)]
    [HasColimit (originalDiagram M R L n)] :
    colimit (diagram M R L n) ≅ colimit (originalDiagram M R L n) :=
  HasColimit.isoOfNatIso (diagramIso M R L n)

/-- The actual colimit comparison preserves the complete original quotient arrow. -/
theorem colimitIso_latchingMap (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) [HasColimit (diagram M R L n)]
    [HasColimit (originalDiagram M R L n)] :
    (colimitIso M R L n).hom ≫ quotientLatchingMap (twoSidedBar (tensorMonad M) R L) n =
      latchingMap M R L n ≫ (carrierIso M R L n).hom := by
  let F := diagram M R L n
  let G := originalDiagram M R L n
  let B : SimplicialObject (E ⥤ D) := twoSidedBar (tensorMonad M) R L
  let eN := terminalCarrier M R L n
  let c := colimitIso M R L n
  let q : colimit G ⟶ B.obj (op ⦋n⦌) := quotientLatchingMap B n
  let t : colimit F ⟶ powerBarObj M R L n := latchingMap M R L n
  change c.hom ≫ q = t ≫ eN.hom
  apply colimit.hom_ext
  intro S
  let eS : F.obj S ≅ G.obj S := (diagramIso M R L n).app S
  let ell : F.obj S ⟶ powerBarObj M R L n := leg M R L S
  let b : G.obj S ⟶ B.obj (op ⦋n⦌) := B.map (cutQuotient S.1).op
  have hι : colimit.ι F S ≫ c.hom = eS.hom ≫ colimit.ι G S :=
    HasColimit.ι_isoOfNatIso_hom (diagramIso M R L n) S
  have hq : colimit.ι G S ≫ q = b := quotientLatchingMap_ι B n S
  have ht : colimit.ι F S ≫ t = ell := latchingMap_ι M R L n S
  have hleg : ell ≫ eN.hom = eS.hom ≫ b := leg_comparison M R L S
  have hleft : colimit.ι F S ≫ (c.hom ≫ q) = eS.hom ≫ b :=
    (Category.assoc (colimit.ι F S) c.hom q).symm.trans
      ((congrArg (fun g : F.obj S ⟶ colimit G => g ≫ q) hι).trans
        ((Category.assoc eS.hom (colimit.ι G S) q).trans
          (congrArg (fun g : G.obj S ⟶ B.obj (op ⦋n⦌) => eS.hom ≫ g) hq)))
  have hright : colimit.ι F S ≫ (t ≫ eN.hom) = ell ≫ eN.hom :=
    (Category.assoc (colimit.ι F S) t eN.hom).symm.trans
      (congrArg (fun g : F.obj S ⟶ powerBarObj M R L n => g ≫ eN.hom) ht)
  exact hleft.trans (hleg.symm.trans hright.symm)

/-- The whole arrow comparison reaches the genuine native bar latching map,
including degree zero and every original retained-cut injection. -/
def latchingArrowIso (M : C) [MonObj M] (R : RightModule (tensorMonad M) D)
    (L : LeftModule E (tensorMonad M)) (n : ℕ) [HasColimit (diagram M R L n)]
    [HasColimit (originalDiagram M R L n)]
    [HasColimitsOfShape (SimplicialObject.latchingIndex n) (E ⥤ D)] :
    Arrow.mk (latchingMap M R L n) ≅
      Arrow.mk (SimplicialObject.latchingMap (twoSidedBar (tensorMonad M) R L) n) :=
  Arrow.isoMk
    (colimitIso M R L n ≪≫ quotientColimitIso (twoSidedBar (tensorMonad M) R L) n)
    (carrierIso M R L n) (by
      rw [Iso.trans_hom]
      change ((colimitIso M R L n).hom ≫
          (quotientColimitIso (twoSidedBar (tensorMonad M) R L) n).hom) ≫
            SimplicialObject.latchingMap (twoSidedBar (tensorMonad M) R L) n =
        latchingMap M R L n ≫ (carrierIso M R L n).hom
      rw [Category.assoc, quotientColimitIso_latchingMap, colimitIso_latchingMap])

end CategoryTheory.Monad.OriginalBarTensorPowerLatching
