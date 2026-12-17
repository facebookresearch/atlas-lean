/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusVerticalTruncation
public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveResolutionSingleUnitNaturality
meta import Lean.Elab.Tactic.Omega

/-!
# Coefficient naturality of vertical right-derived truncation maps

The canonical lower-truncation projection and the canonical inclusion of the single
cohomology object commute with the right-derived transformation induced by a natural
transformation of additive coefficient functors. Consequently the vertical map to the
single-cohomology reader commutes with that transformation too. Its comparison is the
existing isomorphism earned from the actual single-to-truncation map.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory.Plus

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

/-- The existing single-object shift comparison commutes with every transformation
compatible with the native shift structures. -/
@[reassoc]
theorem singleFunctorCompHomologyFunctorShiftIsoOfEq_naturality
    {Φ Ψ : Plus C ⥤ Plus D} [Φ.CommShift ℤ] [Ψ.CommShift ℤ]
    (τ : Φ ⟶ Ψ) [τ.CommShift ℤ] (p q r : ℤ) (hr : p + q = r) (X : C) :
    (homologyFunctor D r).map (τ.app ((singleFunctor C q).obj X)) ≫
        (singleFunctorCompHomologyFunctorShiftIsoOfEq Ψ p q r hr).hom.app X =
      (singleFunctorCompHomologyFunctorShiftIsoOfEq Φ p q r hr).hom.app X ≫
        (homologyFunctor D p).map (τ.app ((singleFunctor C 0).obj X)) := by
  let S := (singleFunctor C 0).obj X
  let s := ((singleFunctors C).shiftIso (-q) q 0 (by omega)).symm.app X
  let H := homologyFunctor D r
  let P := homologyFunctor D p
  let h := (homologyFunctor D 0).shiftIso (-q) r p (by omega)
  let aF := H.map (Φ.map s.hom)
  let aG := H.map (Ψ.map s.hom)
  let bF := H.map ((Φ.commShiftIso (-q)).hom.app S)
  let bG := H.map ((Ψ.commShiftIso (-q)).hom.app S)
  let cF := h.hom.app (Φ.obj S)
  let cG := h.hom.app (Ψ.obj S)
  let δQ := H.map (τ.app ((singleFunctor C q).obj X))
  let δS := H.map (τ.app (S⟦-q⟧))
  let δT := H.map ((τ.app S)⟦-q⟧')
  let δ0 := P.map (τ.app S)
  have h₁ : δQ ≫ aG = aF ≫ δS :=
    (H.map_comp _ _).symm.trans
      ((H.congr_map (τ.naturality s.hom).symm).trans (H.map_comp _ _))
  have h₂ : δS ≫ bG = bF ≫ δT :=
    (H.map_comp _ _).symm.trans
      ((H.congr_map (τ.shift_app_comm (-q) S).symm).trans (H.map_comp _ _))
  have h₃ : δT ≫ cG = cF ≫ δ0 := h.hom.naturality (τ.app S)
  dsimp only [singleFunctorCompHomologyFunctorShiftIsoOfEq, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app]
  change δQ ≫ (aG ≫ bG ≫ cG) = (aF ≫ bF ≫ cF) ≫ δ0
  calc
    _ = (δQ ≫ aG) ≫ (bG ≫ cG) := (Category.assoc _ _ _).symm
    _ = (aF ≫ δS) ≫ (bG ≫ cG) := congrArg (fun f => f ≫ (bG ≫ cG)) h₁
    _ = aF ≫ ((δS ≫ bG) ≫ cG) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun f => aF ≫ f) (Category.assoc _ _ _).symm)
    _ = aF ≫ ((bF ≫ δT) ≫ cG) := congrArg (fun f => aF ≫ (f ≫ cG)) h₂
    _ = (aF ≫ bF) ≫ (δT ≫ cG) :=
      (congrArg (fun f => aF ≫ f) (Category.assoc _ _ _)).trans
        (Category.assoc _ _ _).symm
    _ = (aF ≫ bF) ≫ (cF ≫ δ0) := congrArg (fun f => (aF ≫ bF) ≫ f) h₃
    _ = _ := (Category.assoc _ _ _).symm.trans
      (congrArg (fun f => f ≫ δ0) (Category.assoc _ _ _))

end DerivedCategory.Plus

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  [EnoughInjectives C] {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

/-- The actual derived coefficient transformation commutes with the original
lower-truncation projection. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalTruncation_naturality
    (n : ℤ) (K : DerivedCategory.Plus C) :
    F.rightDerivedFunctorPlus.map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n).app K) ≫
      α.rightDerivedFunctorPlus.app
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).obj K) =
    α.rightDerivedFunctorPlus.app K ≫
      G.rightDerivedFunctorPlus.map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n).app K) :=
  α.rightDerivedFunctorPlus.naturality _

/-- The earned comparison from a single cohomology object to the lower truncation
commutes with the actual right-derived coefficient transformation. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleToTruncGEHomologyIso_naturality
    (n : ℤ) (K : DerivedCategory.Plus C) :
    (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (α.rightDerivedFunctorPlus.app
            (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).obj K)) =
      (DerivedCategory.Plus.homologyFunctor D n).map
          (α.rightDerivedFunctorPlus.app
            ((DerivedCategory.Plus.singleFunctor C n).obj
              ((DerivedCategory.Plus.homologyFunctor C n).obj K))) ≫
        (G.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K).hom := by
  let H := DerivedCategory.Plus.homologyFunctor D n
  let u := (DerivedCategory.Plus.homologyToTruncGE (C := C) n).app K
  change H.map (F.rightDerivedFunctorPlus.map u) ≫ H.map _ =
    H.map _ ≫ H.map (G.rightDerivedFunctorPlus.map u)
  exact (H.map_comp _ _).symm.trans
    ((H.congr_map (α.rightDerivedFunctorPlus.naturality u)).trans (H.map_comp _ _))

/-- The vertical map to the actual single-cohomology reader is natural in the
coefficient functor. In particular this applies to restriction of sections between two
objects of the same site, without an inverse-image comparison premise. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalEdgeToSingle_naturality
    (n : ℤ) (K : DerivedCategory.Plus C) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (α.rightDerivedFunctorPlus.app K) ≫
      G.rightDerivedFunctorPlusVerticalEdgeToSingle n K =
    F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫
      (DerivedCategory.Plus.homologyFunctor D n).map
        (α.rightDerivedFunctorPlus.app
          ((DerivedCategory.Plus.singleFunctor C n).obj
            ((DerivedCategory.Plus.homologyFunctor C n).obj K))) := by
  let H := DerivedCategory.Plus.homologyFunctor D n
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let A := H.map (α.rightDerivedFunctorPlus.app K)
  let B := H.map (α.rightDerivedFunctorPlus.app
    ((DerivedCategory.Plus.singleFunctor C n).obj
      ((DerivedCategory.Plus.homologyFunctor C n).obj K)))
  let T := H.map (α.rightDerivedFunctorPlus.app ((t.truncGE n).obj K))
  let vF := H.map ((F.rightDerivedFunctorPlusVerticalTruncation n).app K)
  let vG := H.map ((G.rightDerivedFunctorPlusVerticalTruncation n).app K)
  let eF := F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K
  let eG := G.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K
  have hπ : A ≫ vG = vF ≫ T := by
    exact (H.map_comp _ _).symm.trans
      ((H.congr_map (α.rightDerivedFunctorPlusVerticalTruncation_naturality n K).symm).trans
        (H.map_comp _ _))
  have hη : eF.hom ≫ T = B ≫ eG.hom :=
    α.rightDerivedFunctorPlusSingleToTruncGEHomologyIso_naturality n K
  apply (cancel_mono eG.hom).1
  calc
    _ = A ≫ vG := by
      rw [Category.assoc, G.rightDerivedFunctorPlusVerticalEdgeToSingle_comp]
    _ = vF ≫ T := hπ
    _ = (F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ eF.hom) ≫ T :=
      congrArg (fun f => f ≫ T) (F.rightDerivedFunctorPlusVerticalEdgeToSingle_comp n K).symm
    _ = F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ (eF.hom ≫ T) :=
      Category.assoc _ _ _
    _ = F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ (B ≫ eG.hom) :=
      congrArg (fun f => F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ f) hη
    _ = _ := (Category.assoc _ _ _).symm

/-- The actual single-object comparison from degree `n` to degree zero commutes
with the native right-derived coefficient transformation. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleHomologyIsoZero_naturality (n : ℤ) (X : C) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C n).obj X)) ≫
      (G.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.app X =
    (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.app X ≫
      (DerivedCategory.Plus.homologyFunctor D 0).map
        (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X)) := by
  simpa only [Functor.rightDerivedFunctorPlusSingleHomologyIsoZero, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id] using
      DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq_naturality
        α.rightDerivedFunctorPlus 0 n n (zero_add n) X

section LeftExact

variable [PreservesFiniteLimits F] [PreservesFiniteLimits G]

/-- The existing underived single-object reader is the shifted reader followed by
the inverse of the actual degree-zero single-object unit. -/
theorem rightDerivedFunctorPlusSingleHomologyIsoSelf_hom_eq (n : ℤ) (X : C) :
    (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom.app X =
      (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.app X ≫
        F.rightDerivedFunctorPlusZeroIso.hom.app X := by
  simp only [Functor.rightDerivedFunctorPlusSingleHomologyIsoSelf,
    Functor.rightDerivedFunctorPlusSingleZeroIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.associator_hom_app, Category.id_comp, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]

/-- The existing unit-normalized single-object reader is natural in the coefficient
functor in every integer degree. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleHomologyIsoSelf_naturality (n : ℤ) (X : C) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C n).obj X)) ≫
      (G.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom.app X =
    (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom.app X ≫ α.app X := by
  let a := (DerivedCategory.Plus.homologyFunctor D n).map
    (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C n).obj X))
  let b := (DerivedCategory.Plus.homologyFunctor D 0).map
    (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C 0).obj X))
  let sF := (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.app X
  let sG := (G.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.app X
  let eF := F.rightDerivedFunctorPlusZeroIso.hom.app X
  let eG := G.rightDerivedFunctorPlusZeroIso.hom.app X
  have hs : a ≫ sG = sF ≫ b := α.rightDerivedFunctorPlusSingleHomologyIsoZero_naturality n X
  have he : b ≫ eG = eF ≫ α.app X := α.rightDerivedFunctorPlusZeroIso_naturality X
  rw [rightDerivedFunctorPlusSingleHomologyIsoSelf_hom_eq (F := G) n X,
    rightDerivedFunctorPlusSingleHomologyIsoSelf_hom_eq (F := F) n X]
  change a ≫ (sG ≫ eG) = (sF ≫ eF) ≫ α.app X
  calc
    _ = (a ≫ sG) ≫ eG := (Category.assoc _ _ _).symm
    _ = (sF ≫ b) ≫ eG := congrArg (fun f => f ≫ eG) hs
    _ = sF ≫ (b ≫ eG) := Category.assoc _ _ _
    _ = sF ≫ (eF ≫ α.app X) := congrArg (fun f => sF ≫ f) he
    _ = _ := (Category.assoc _ _ _).symm

/-- The actual vertical truncation edge map is natural in left-exact coefficient
functors. This is the full restriction square for sections over two objects of the
same site; both right-derived transformations and underived restrictions are canonical. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalEdge_naturality
    (n : ℤ) (K : DerivedCategory.Plus C) :
    (DerivedCategory.Plus.homologyFunctor D n).map
        (α.rightDerivedFunctorPlus.app K) ≫ G.rightDerivedFunctorPlusVerticalEdge n K =
      F.rightDerivedFunctorPlusVerticalEdge n K ≫
        α.app ((DerivedCategory.Plus.homologyFunctor C n).obj K) := by
  let X := (DerivedCategory.Plus.homologyFunctor C n).obj K
  let a := (DerivedCategory.Plus.homologyFunctor D n).map (α.rightDerivedFunctorPlus.app K)
  let b := (DerivedCategory.Plus.homologyFunctor D n).map
    (α.rightDerivedFunctorPlus.app ((DerivedCategory.Plus.singleFunctor C n).obj X))
  let eF := (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom.app X
  let eG := (G.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom.app X
  have hv : a ≫ G.rightDerivedFunctorPlusVerticalEdgeToSingle n K =
      F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ b :=
    α.rightDerivedFunctorPlusVerticalEdgeToSingle_naturality n K
  have he : b ≫ eG = eF ≫ α.app X :=
    α.rightDerivedFunctorPlusSingleHomologyIsoSelf_naturality n X
  unfold Functor.rightDerivedFunctorPlusVerticalEdge
  change a ≫ (G.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ eG) =
    (F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ eF) ≫ α.app X
  calc
    _ = (a ≫ G.rightDerivedFunctorPlusVerticalEdgeToSingle n K) ≫ eG :=
      (Category.assoc _ _ _).symm
    _ = (F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ b) ≫ eG :=
      congrArg (fun f => f ≫ eG) hv
    _ = F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ (b ≫ eG) :=
      Category.assoc _ _ _
    _ = F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ (eF ≫ α.app X) :=
      congrArg (fun f => F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ f) he
    _ = _ := (Category.assoc _ _ _).symm

end LeftExact

end CategoryTheory.NatTrans
