/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import MathlibExt.Algebra.Homology.HomotopyCofiber
public meta import Lean.Elab.Tactic.Omega

/-!
# Signed shift coordinates of homotopy cofibers

The native comparison between the shifted mapping cone and the cone of
the shifted arrow retains the target coordinate and multiplies the
shifted source coordinate by the integer sign of the shift. These
coordinate formulas make the native comparison natural in strict
arrow squares. The mapping-cone and signed-shift constructions are
the existing native ones.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex

universe uC vC uD vD

namespace CochainComplex.mappingCone

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {K L K' L' : CochainComplex C ℤ} (φ : K ⟶ L)

/-- The native cone-shift comparison multiplies the shifted source projection by the shift sign. -/
@[reassoc]
theorem shiftIso_hom_fst_v (n p q : ℤ) (hpq : p + 1 = q) :
    (shiftIso φ n).hom.f p ≫ (fst (φ⟦n⟧')).1.v p q hpq =
      n.negOnePow • (fst φ).1.v (p + n) (q + n) (show (p + n) + 1 = q + n by omega) := by
  dsimp only [shiftIso]
  rw [lift_f_fst_v]
  simp only [Cocycle.coe_units_smul, Cocycle.shift_coe,
    Cochain.units_smul_v, Cochain.shift_v']

/-- The native cone-shift comparison retains the target projection without an additional sign. -/
@[reassoc]
theorem shiftIso_hom_snd_v (n p : ℤ) :
    (shiftIso φ n).hom.f p ≫ (snd (φ⟦n⟧')).v p p (add_zero p) =
      (snd φ).v (p + n) (p + n) (add_zero (p + n)) := by
  dsimp only [shiftIso]
  rw [lift_f_snd_v]
  simp only [Cochain.shift_v']

/-- The shifted original source inclusion acquires exactly the integer shift sign. -/
@[reassoc]
theorem inlX_shiftIso_hom_f (n p q : ℤ) (hpq : p + 1 = q) :
    HomologicalComplex.homotopyCofiber.inlX φ (q + n) (p + n) (show (p + n) + 1 = q + n by omega) ≫
        (shiftIso φ n).hom.f p =
      n.negOnePow • HomologicalComplex.homotopyCofiber.inlX (φ⟦n⟧') q p hpq := by
  let θp : HomologicalComplex.homotopyCofiber.X φ (p + n) ⟶
      HomologicalComplex.homotopyCofiber.X (φ⟦n⟧') p := (shiftIso φ n).hom.f p
  have hfst : θp ≫ HomologicalComplex.homotopyCofiber.fstX (φ⟦n⟧') p q hpq =
      n.negOnePow • HomologicalComplex.homotopyCofiber.fstX φ
        (p + n) (q + n) (show (p + n) + 1 = q + n by omega) :=
    shiftIso_hom_fst_v φ n p q hpq
  have hsnd : θp ≫ HomologicalComplex.homotopyCofiber.sndX (φ⟦n⟧') p =
      HomologicalComplex.homotopyCofiber.sndX φ (p + n) := shiftIso_hom_snd_v φ n p
  change HomologicalComplex.homotopyCofiber.inlX φ
      (q + n) (p + n) (show (p + n) + 1 = q + n by omega) ≫ θp = _
  refine HomologicalComplex.homotopyCofiber.ext_to_X (φ⟦n⟧') p q hpq ?_ ?_
  · rw [Category.assoc, hfst]
    simp only [Linear.comp_units_smul, Linear.units_smul_comp,
      HomologicalComplex.homotopyCofiber.inlX_fstX]
  · rw [Category.assoc, hsnd]
    simp only [Linear.units_smul_comp, HomologicalComplex.homotopyCofiber.inlX_sndX,
      smul_zero]

/-- The shifted original target inclusion is retained by the native cone-shift comparison. -/
@[reassoc]
theorem inrX_shiftIso_hom_f (n p : ℤ) :
    HomologicalComplex.homotopyCofiber.inrX φ (p + n) ≫ (shiftIso φ n).hom.f p =
      HomologicalComplex.homotopyCofiber.inrX (φ⟦n⟧') p := by
  let θp : HomologicalComplex.homotopyCofiber.X φ (p + n) ⟶
      HomologicalComplex.homotopyCofiber.X (φ⟦n⟧') p := (shiftIso φ n).hom.f p
  have hfst : θp ≫ HomologicalComplex.homotopyCofiber.fstX (φ⟦n⟧') p (p + 1) rfl =
      n.negOnePow • HomologicalComplex.homotopyCofiber.fstX φ
        (p + n) (p + 1 + n) (show (p + n) + 1 = p + 1 + n by omega) :=
    shiftIso_hom_fst_v φ n p (p + 1) rfl
  have hsnd : θp ≫ HomologicalComplex.homotopyCofiber.sndX (φ⟦n⟧') p =
      HomologicalComplex.homotopyCofiber.sndX φ (p + n) := shiftIso_hom_snd_v φ n p
  change HomologicalComplex.homotopyCofiber.inrX φ (p + n) ≫ θp = _
  refine HomologicalComplex.homotopyCofiber.ext_to_X (φ⟦n⟧') p (p + 1) rfl ?_ ?_
  · rw [Category.assoc, hfst]
    simp only [Linear.comp_units_smul, HomologicalComplex.homotopyCofiber.inrX_fstX,
      smul_zero]
  · rw [Category.assoc, hsnd]
    simp only [HomologicalComplex.homotopyCofiber.inrX_sndX]

/-- The native signed cone-shift comparison is natural in strict arrow squares. -/
@[reassoc]
theorem shiftIso_naturality {ψ : K' ⟶ L'}
    (a : Arrow.mk φ ⟶ Arrow.mk ψ) (n : ℤ) :
    (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n).map
        (HomologicalComplex.homotopyCofiber.mapArrowHom φ ψ
          (fun j => ⟨j - 1, by simp⟩) a) ≫ (shiftIso ψ n).hom =
      (shiftIso φ n).hom ≫ HomologicalComplex.homotopyCofiber.mapArrowHom
        (φ⟦n⟧') (ψ⟦n⟧') (fun j => ⟨j - 1, by simp⟩)
        ((CategoryTheory.shiftFunctor (CochainComplex C ℤ) n).mapArrow.map a) := by
  let an := (CategoryTheory.shiftFunctor (CochainComplex C ℤ) n).mapArrow.map a
  ext p
  let θφ : HomologicalComplex.homotopyCofiber.X φ (p + n) ⟶
      HomologicalComplex.homotopyCofiber.X (φ⟦n⟧') p := (shiftIso φ n).hom.f p
  let θψ : HomologicalComplex.homotopyCofiber.X ψ (p + n) ⟶
      HomologicalComplex.homotopyCofiber.X (ψ⟦n⟧') p := (shiftIso ψ n).hom.f p
  let ap : HomologicalComplex.homotopyCofiber.X φ (p + n) ⟶
      HomologicalComplex.homotopyCofiber.X ψ (p + n) :=
    (HomologicalComplex.homotopyCofiber.mapArrowHom φ ψ
      (fun j => ⟨j - 1, by simp⟩) a).f (p + n)
  let bp : HomologicalComplex.homotopyCofiber.X (φ⟦n⟧') p ⟶
      HomologicalComplex.homotopyCofiber.X (ψ⟦n⟧') p :=
    (HomologicalComplex.homotopyCofiber.mapArrowHom (φ⟦n⟧') (ψ⟦n⟧')
      (fun j => ⟨j - 1, by simp⟩) an).f p
  change ap ≫ θψ = θφ ≫ bp
  refine HomologicalComplex.homotopyCofiber.ext_from_X φ
    (p + 1 + n) (p + n) (show (p + n) + 1 = p + 1 + n by omega) ?_ ?_
  · change HomologicalComplex.homotopyCofiber.inlX φ
      (p + 1 + n) (p + n) (show (p + n) + 1 = p + 1 + n by omega) ≫
        ap ≫ θψ =
      HomologicalComplex.homotopyCofiber.inlX φ
        (p + 1 + n) (p + n) (show (p + n) + 1 = p + 1 + n by omega) ≫ θφ ≫ bp
    erw [HomologicalComplex.homotopyCofiber.inlX_mapArrowHom_assoc]
    erw [inlX_shiftIso_hom_f, inlX_shiftIso_hom_f_assoc]
    simp only [Linear.comp_units_smul, Linear.units_smul_comp]
    erw [HomologicalComplex.homotopyCofiber.inlX_mapArrowHom]
    rfl
  · change HomologicalComplex.homotopyCofiber.inrX φ (p + n) ≫ ap ≫ θψ =
      HomologicalComplex.homotopyCofiber.inrX φ (p + n) ≫ θφ ≫ bp
    erw [HomologicalComplex.homotopyCofiber.inrX_mapArrowHom_assoc]
    erw [inrX_shiftIso_hom_f, inrX_shiftIso_hom_f_assoc]
    exact (HomologicalComplex.homotopyCofiber.inrX_mapArrowHom
      (fun j => ⟨j - 1, by simp⟩) an p).symm

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]

/-- The native coefficient commutation with signed shifts identifies the
coefficient image of a shifted arrow with the shifted coefficient arrow. -/
noncomputable def coefficientShiftArrowIso (n : ℤ) :
    Arrow.mk ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (φ⟦n⟧')) ≅
      Arrow.mk (((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)⟦n⟧') :=
  ((Functor.mapArrowFunctor _ _).mapIso
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n)).app (Arrow.mk φ)

private lemma coefficientShiftArrowIso_naturality (η : F ⟶ G) (n : ℤ) :
    (CategoryTheory.shiftFunctor (CochainComplex D ℤ) n).mapArrow.map
        (((Functor.mapArrowFunctor _ _).map
          (η.mapHomologicalComplex (ComplexShape.up ℤ))).app (Arrow.mk φ)) ≫
        (coefficientShiftArrowIso φ G n).inv =
      (coefficientShiftArrowIso φ F n).inv ≫
        (((Functor.mapArrowFunctor _ _).map
          (η.mapHomologicalComplex (ComplexShape.up ℤ))).app (Arrow.mk (φ⟦n⟧'))) := by
  apply Arrow.hom_ext _ _
  · change ((η.mapHomologicalComplex (ComplexShape.up ℤ)).app K)⟦n⟧' ≫
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).inv.app K =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).inv.app K ≫
        (η.mapHomologicalComplex (ComplexShape.up ℤ)).app (K⟦n⟧)
    rw [NatTrans.shift_app (η.mapHomologicalComplex (ComplexShape.up ℤ)) n K]
    erw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  · change ((η.mapHomologicalComplex (ComplexShape.up ℤ)).app L)⟦n⟧' ≫
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).inv.app L =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).inv.app L ≫
        (η.mapHomologicalComplex (ComplexShape.up ℤ)).app (L⟦n⟧)
    rw [NatTrans.shift_app (η.mapHomologicalComplex (ComplexShape.up ℤ)) n L]
    erw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

/-- The native cone-shift comparison is compatible with arbitrary additive
coefficient transformations through the native coefficient shift isomorphisms. -/
theorem shiftIso_coefficient_naturality (η : F ⟶ G) (n : ℤ) :
    let aη := ((Functor.mapArrowFunctor _ _).map
      (η.mapHomologicalComplex (ComplexShape.up ℤ))).app (Arrow.mk φ)
    let aηn := ((Functor.mapArrowFunctor _ _).map
      (η.mapHomologicalComplex (ComplexShape.up ℤ))).app (Arrow.mk (φ⟦n⟧'))
    let H := homotopyCofiberFunctor (C := D)
      (c := ComplexShape.up ℤ) (fun j => ⟨j - 1, by simp⟩)
    (CategoryTheory.shiftFunctor (CochainComplex D ℤ) n).map (H.map aη) ≫
        (shiftIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) n).hom ≫
        H.map (coefficientShiftArrowIso φ G n).inv =
      (shiftIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) n).hom ≫
        H.map (coefficientShiftArrowIso φ F n).inv ≫ H.map aηn := by
  let aη := ((Functor.mapArrowFunctor _ _).map
    (η.mapHomologicalComplex (ComplexShape.up ℤ))).app (Arrow.mk φ)
  let aηn := ((Functor.mapArrowFunctor _ _).map
    (η.mapHomologicalComplex (ComplexShape.up ℤ))).app (Arrow.mk (φ⟦n⟧'))
  let H := homotopyCofiberFunctor (C := D)
    (c := ComplexShape.up ℤ) (fun j => ⟨j - 1, by simp⟩)
  let aηs := (CategoryTheory.shiftFunctor (CochainComplex D ℤ) n).mapArrow.map aη
  have hshift :
      (CategoryTheory.shiftFunctor (CochainComplex D ℤ) n).map (H.map aη) ≫
        (shiftIso ((G.mapHomologicalComplex (.up ℤ)).map φ) n).hom =
      (shiftIso ((F.mapHomologicalComplex (.up ℤ)).map φ) n).hom ≫ H.map aηs :=
    shiftIso_naturality ((F.mapHomologicalComplex (.up ℤ)).map φ) aη n
  have harrow : aηs ≫ (coefficientShiftArrowIso φ G n).inv =
      (coefficientShiftArrowIso φ F n).inv ≫ aηn :=
    coefficientShiftArrowIso_naturality φ F G η n
  calc
    _ = (shiftIso ((F.mapHomologicalComplex (.up ℤ)).map φ) n).hom ≫
        H.map aηs ≫ H.map (coefficientShiftArrowIso φ G n).inv :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ H.map (coefficientShiftArrowIso φ G n).inv) hshift).trans
          (Category.assoc _ _ _))
    _ = (shiftIso ((F.mapHomologicalComplex (.up ℤ)).map φ) n).hom ≫
        H.map (aηs ≫ (coefficientShiftArrowIso φ G n).inv) :=
      congrArg (fun f => (shiftIso ((F.mapHomologicalComplex (.up ℤ)).map φ) n).hom ≫ f)
        (H.map_comp aηs (coefficientShiftArrowIso φ G n).inv).symm
    _ = (shiftIso ((F.mapHomologicalComplex (.up ℤ)).map φ) n).hom ≫
        H.map ((coefficientShiftArrowIso φ F n).inv ≫ aηn) :=
      congrArg (fun f =>
        (shiftIso ((F.mapHomologicalComplex (.up ℤ)).map φ) n).hom ≫ H.map f) harrow
    _ = _ :=
      congrArg (fun f => (shiftIso ((F.mapHomologicalComplex (.up ℤ)).map φ) n).hom ≫ f)
        (H.map_comp (coefficientShiftArrowIso φ F n).inv aηn)

end Coefficients

end CochainComplex.mappingCone
