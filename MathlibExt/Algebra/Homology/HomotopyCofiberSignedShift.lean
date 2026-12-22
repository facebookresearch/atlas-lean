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
      HomologicalComplex.homotopyCofiber.sndX φ (p + n) := by
    have h := shiftIso_hom_snd_v φ n p
    have hs : (snd (φ⟦n⟧')).v p p (add_zero p) =
        HomologicalComplex.homotopyCofiber.sndX (φ⟦n⟧') p :=
      Cochain.ofHoms_v _ p
    have ht : (snd φ).v (p + n) (p + n) (add_zero (p + n)) =
        HomologicalComplex.homotopyCofiber.sndX φ (p + n) :=
      Cochain.ofHoms_v _ (p + n)
    rw [hs, ht] at h
    exact h
  have hpn : (ComplexShape.up ℤ).Rel (p + n) (q + n) := by
    change (p + n) + 1 = q + n
    omega
  have hpq' : (ComplexShape.up ℤ).Rel p q := by
    change p + 1 = q
    exact hpq
  change HomologicalComplex.homotopyCofiber.inlX φ
      (q + n) (p + n) (show (p + n) + 1 = q + n by omega) ≫ θp = _
  refine HomologicalComplex.homotopyCofiber.ext_to_X (φ⟦n⟧') p q hpq ?_ ?_
  · rw [Category.assoc, hfst]
    simp only [Linear.comp_units_smul, Linear.units_smul_comp]
    erw [HomologicalComplex.homotopyCofiber.inlX_fstX φ (q + n) (p + n) hpn,
      HomologicalComplex.homotopyCofiber.inlX_fstX (φ⟦n⟧') q p hpq'] <;> rfl
  · rw [Category.assoc, hsnd]
    simp only [Linear.units_smul_comp]
    erw [HomologicalComplex.homotopyCofiber.inlX_sndX φ (q + n) (p + n) hpn,
      HomologicalComplex.homotopyCofiber.inlX_sndX (φ⟦n⟧') q p hpq']
    simp only [smul_zero]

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
      HomologicalComplex.homotopyCofiber.sndX φ (p + n) := by
    have h := shiftIso_hom_snd_v φ n p
    have hs : (snd (φ⟦n⟧')).v p p (add_zero p) =
        HomologicalComplex.homotopyCofiber.sndX (φ⟦n⟧') p :=
      Cochain.ofHoms_v _ p
    have ht : (snd φ).v (p + n) (p + n) (add_zero (p + n)) =
        HomologicalComplex.homotopyCofiber.sndX φ (p + n) :=
      Cochain.ofHoms_v _ (p + n)
    rw [hs, ht] at h
    exact h
  have hpn : (ComplexShape.up ℤ).Rel (p + n) (p + 1 + n) := by
    change (p + n) + 1 = p + 1 + n
    omega
  have hpq : (ComplexShape.up ℤ).Rel p (p + 1) := by
    change p + 1 = p + 1
    rfl
  change HomologicalComplex.homotopyCofiber.inrX φ (p + n) ≫ θp = _
  refine HomologicalComplex.homotopyCofiber.ext_to_X (φ⟦n⟧') p (p + 1) rfl ?_ ?_
  · rw [Category.assoc, hfst]
    simp only [Linear.comp_units_smul]
    erw [HomologicalComplex.homotopyCofiber.inrX_fstX φ (p + n) (p + 1 + n) hpn,
      HomologicalComplex.homotopyCofiber.inrX_fstX (φ⟦n⟧') p (p + 1) hpq]
    simp only [smul_zero]
  · rw [Category.assoc, hsnd]
    simp only [HomologicalComplex.homotopyCofiber.inrX_sndX]
    rfl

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
  · have hpn : (ComplexShape.up ℤ).Rel (p + n) (p + 1 + n) := by
      change (p + n) + 1 = p + 1 + n
      omega
    have hpq : (ComplexShape.up ℤ).Rel p (p + 1) := by
      change p + 1 = p + 1
      rfl
    have hmap : HomologicalComplex.homotopyCofiber.inlX φ
        (p + 1 + n) (p + n) hpn ≫ ap =
        a.left.f (p + 1 + n) ≫ HomologicalComplex.homotopyCofiber.inlX ψ
          (p + 1 + n) (p + n) hpn :=
      HomologicalComplex.homotopyCofiber.inlX_mapArrowHom
        (fun j => ⟨j - 1, by simp⟩) a (p + 1 + n) (p + n) hpn
    have hφ : HomologicalComplex.homotopyCofiber.inlX φ
        (p + 1 + n) (p + n) hpn ≫ θφ =
        n.negOnePow • HomologicalComplex.homotopyCofiber.inlX (φ⟦n⟧') (p + 1) p hpq :=
      inlX_shiftIso_hom_f φ n p (p + 1) rfl
    have hψ : HomologicalComplex.homotopyCofiber.inlX ψ
        (p + 1 + n) (p + n) hpn ≫ θψ =
        n.negOnePow • HomologicalComplex.homotopyCofiber.inlX (ψ⟦n⟧') (p + 1) p hpq :=
      inlX_shiftIso_hom_f ψ n p (p + 1) rfl
    have hmapn : HomologicalComplex.homotopyCofiber.inlX (φ⟦n⟧') (p + 1) p hpq ≫ bp =
        an.left.f (p + 1) ≫ HomologicalComplex.homotopyCofiber.inlX (ψ⟦n⟧') (p + 1) p hpq :=
      HomologicalComplex.homotopyCofiber.inlX_mapArrowHom
        (fun j => ⟨j - 1, by simp⟩) an (p + 1) p hpq
    have ha : an.left.f (p + 1) = a.left.f (p + 1 + n) := by rfl
    calc
      _ = (a.left.f (p + 1 + n) ≫ HomologicalComplex.homotopyCofiber.inlX ψ
          (p + 1 + n) (p + n) hpn) ≫ θψ :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ θψ) hmap)
      _ = a.left.f (p + 1 + n) ≫
          (n.negOnePow • HomologicalComplex.homotopyCofiber.inlX (ψ⟦n⟧') (p + 1) p hpq) :=
        (Category.assoc _ _ _).trans (congrArg (fun f => a.left.f (p + 1 + n) ≫ f) hψ)
      _ = n.negOnePow • (an.left.f (p + 1) ≫
          HomologicalComplex.homotopyCofiber.inlX (ψ⟦n⟧') (p + 1) p hpq) := by
        rw [ha, Linear.comp_units_smul]
      _ = n.negOnePow •
          (HomologicalComplex.homotopyCofiber.inlX (φ⟦n⟧') (p + 1) p hpq ≫ bp) :=
        congrArg (fun f => n.negOnePow • f) hmapn.symm
      _ = (n.negOnePow • HomologicalComplex.homotopyCofiber.inlX
          (φ⟦n⟧') (p + 1) p hpq) ≫ bp := by rw [Linear.units_smul_comp]
      _ = HomologicalComplex.homotopyCofiber.inlX φ
          (p + 1 + n) (p + n) hpn ≫ θφ ≫ bp :=
        (congrArg (fun f => f ≫ bp) hφ).symm.trans (Category.assoc _ _ _)
  · have hmap : HomologicalComplex.homotopyCofiber.inrX φ (p + n) ≫ ap =
        a.right.f (p + n) ≫ HomologicalComplex.homotopyCofiber.inrX ψ (p + n) :=
      HomologicalComplex.homotopyCofiber.inrX_mapArrowHom
        (fun j => ⟨j - 1, by simp⟩) a (p + n)
    have hφ : HomologicalComplex.homotopyCofiber.inrX φ (p + n) ≫ θφ =
        HomologicalComplex.homotopyCofiber.inrX (φ⟦n⟧') p := inrX_shiftIso_hom_f φ n p
    have hψ : HomologicalComplex.homotopyCofiber.inrX ψ (p + n) ≫ θψ =
        HomologicalComplex.homotopyCofiber.inrX (ψ⟦n⟧') p := inrX_shiftIso_hom_f ψ n p
    have hmapn : HomologicalComplex.homotopyCofiber.inrX (φ⟦n⟧') p ≫ bp =
        an.right.f p ≫ HomologicalComplex.homotopyCofiber.inrX (ψ⟦n⟧') p :=
      HomologicalComplex.homotopyCofiber.inrX_mapArrowHom
        (fun j => ⟨j - 1, by simp⟩) an p
    have ha : an.right.f p = a.right.f (p + n) := by rfl
    calc
      _ = (a.right.f (p + n) ≫ HomologicalComplex.homotopyCofiber.inrX ψ (p + n)) ≫ θψ :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ θψ) hmap)
      _ = a.right.f (p + n) ≫ HomologicalComplex.homotopyCofiber.inrX (ψ⟦n⟧') p :=
        (Category.assoc _ _ _).trans (congrArg (fun f => a.right.f (p + n) ≫ f) hψ)
      _ = an.right.f p ≫ HomologicalComplex.homotopyCofiber.inrX (ψ⟦n⟧') p := by rw [ha]
      _ = HomologicalComplex.homotopyCofiber.inrX (φ⟦n⟧') p ≫ bp := hmapn.symm
      _ = HomologicalComplex.homotopyCofiber.inrX φ (p + n) ≫ θφ ≫ bp :=
        (congrArg (fun f => f ≫ bp) hφ).symm.trans (Category.assoc _ _ _)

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
    simp only [Category.assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]
  · change ((η.mapHomologicalComplex (ComplexShape.up ℤ)).app L)⟦n⟧' ≫
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).inv.app L =
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).inv.app L ≫
        (η.mapHomologicalComplex (ComplexShape.up ℤ)).app (L⟦n⟧)
    rw [NatTrans.shift_app (η.mapHomologicalComplex (ComplexShape.up ℤ)) n L]
    simp only [Category.assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]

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
