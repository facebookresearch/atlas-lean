/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.SimplicialCoefficientFamilies
import MathlibExt.Algebra.Category.ModuleCat.SimplicialCoefficientLiftHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Tactic.NormNum

/-!
# A nonzero normalized interval homotopy with lifted integer coefficients

Linearize the actual projection Δ[0] × Δ[1] → Δ[1] over the integers. Its endpoints send the
point generator to the two distinct vertices. Mathlib's Moore convention removes the last
face, so the normalized edge includes as the edge minus the degenerate initial vertex and
has boundary the final vertex minus the initial vertex. The native simplicial homotopy has
normalized component −edge, detected by coefficient −1.

Independent pure tensors with coefficient ULift¹ ℤ exercise the normalization/lifting
comparison. The genuine coefficient map x ↦ ULift.up (2*x), represented at the common lifted
height, gives coefficient −2 along both sides of normalized homotopy naturality.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.SimplicialObject Opposite AlgebraicTopology
open scoped Simplicial TensorProduct

universe v

namespace MathlibExtTest.Algebra.Homology.NormalizedSimplicialCoefficientHomotopyTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev U := ModuleCat.uliftFunctor.{1, 0} ℤ
private abbrev LZ := U.obj Z
private abbrev F : Type ⥤ C := ModuleCat.free ℤ
private abbrev Point : SSet.{0} := Δ[0]
private abbrev Interval : SSet.{0} := Δ[1]
private abbrev X : SimplicialObject C := Point ⋙ F
private abbrev Y : SimplicialObject C := Interval ⋙ F

private def leftEndpoint : Point ⟶ Interval := SSet.ι₀ ≫ SSet.snd Point Interval
private def rightEndpoint : Point ⟶ Interval := SSet.ι₁ ≫ SSet.snd Point Interval

private def intervalHomotopy : SSet.Homotopy leftEndpoint rightEndpoint where
  h := SSet.snd Point Interval
  h₀ := rfl
  h₁ := rfl
  rel := by
    ext n x
    exact x.1.2.elim

private abbrev Hs := intervalHomotopy.toSimplicialObjectHomotopy
private abbrev H := Hs.whiskerRight F
private abbrev pointSimplex : Point.obj (op ⦋0⦌) :=
  SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
private abbrev firstVertex : Interval.obj (op ⦋0⦌) :=
  SSet.stdSimplex.objMk₁ (1 : Fin 2)
private abbrev lastVertex : Interval.obj (op ⦋0⦌) :=
  SSet.stdSimplex.objMk₁ (0 : Fin 2)
private abbrev edgeSimplex : Interval.obj (op ⦋1⦌) :=
  SSet.stdSimplex.objMk₁ (1 : Fin 3)
private abbrev rawPoint : X.obj (op ⦋0⦌) := ModuleCat.freeMk (R := ℤ) pointSimplex
private abbrev rawFirst : Y.obj (op ⦋0⦌) := ModuleCat.freeMk (R := ℤ) firstVertex
private abbrev rawLast : Y.obj (op ⦋0⦌) := ModuleCat.freeMk (R := ℤ) lastVertex
private abbrev rawEdge : Y.obj (op ⦋1⦌) := ModuleCat.freeMk (R := ℤ) edgeSimplex
private abbrev rawDegenerate : Y.obj (op ⦋1⦌) := (Y.σ (0 : Fin 1)).hom rawFirst

private lemma prism_simplex : (Hs.h (0 : Fin 1)) pointSimplex = edgeSimplex := by
  change (SSet.prodStdSimplex₁.nonDegenerateEquiv (0 : Fin 1)).val.2 = edgeSimplex
  exact SSet.prodStdSimplex₁.nonDegenerateEquiv_snd (0 : Fin 1)

private lemma prism_raw : (H.h (0 : Fin 1)).hom rawPoint = rawEdge := by
  change (F.map (Hs.h (0 : Fin 1))).hom (ModuleCat.freeMk (R := ℤ) pointSimplex) = _
  exact (ModuleCat.free_map_apply (R := ℤ) (Hs.h (0 : Fin 1)) pointSimplex).trans
    (congrArg (ModuleCat.freeMk (R := ℤ)) prism_simplex)

private lemma edge_face_zero : (Y.δ (0 : Fin 2)).hom rawEdge = rawLast := by
  have h : Interval.δ (0 : Fin 2) edgeSimplex = lastVertex :=
    SSet.stdSimplex.δ_objMk₁_of_lt (1 : Fin 3) (0 : Fin 2) (by decide)
  exact (ModuleCat.free_map_apply (R := ℤ) (Interval.δ (0 : Fin 2)) edgeSimplex).trans
    (congrArg (ModuleCat.freeMk (R := ℤ)) h)

private lemma edge_face_one : (Y.δ (1 : Fin 2)).hom rawEdge = rawFirst := by
  have h : Interval.δ (1 : Fin 2) edgeSimplex = firstVertex :=
    SSet.stdSimplex.δ_objMk₁_of_le (1 : Fin 3) (1 : Fin 2) (by decide)
  exact (ModuleCat.free_map_apply (R := ℤ) (Interval.δ (1 : Fin 2)) edgeSimplex).trans
    (congrArg (ModuleCat.freeMk (R := ℤ)) h)

example : ((Functor.whiskerRight leftEndpoint F).app (op ⦋0⦌)).hom rawPoint = rawFirst ∧
    ((Functor.whiskerRight rightEndpoint F).app (op ⦋0⦌)).hom rawPoint = rawLast := by
  have hf := congrArg (fun f => f.hom rawPoint) (H.h_last_comp_δ_last 0)
  have hg := congrArg (fun f => f.hom rawPoint) (H.h_zero_comp_δ_zero 0)
  change (Y.δ (1 : Fin 2)).hom ((H.h (0 : Fin 1)).hom rawPoint) =
    ((Functor.whiskerRight leftEndpoint F).app (op ⦋0⦌)).hom rawPoint at hf
  change (Y.δ (0 : Fin 2)).hom ((H.h (0 : Fin 1)).hom rawPoint) =
    ((Functor.whiskerRight rightEndpoint F).app (op ⦋0⦌)).hom rawPoint at hg
  rw [prism_raw, edge_face_one] at hf
  rw [prism_raw, edge_face_zero] at hg
  exact ⟨hf.symm, hg.symm⟩

private abbrev moore (W : SimplicialObject (ModuleCat.{v} ℤ)) :=
  (normalizedMooreComplex (ModuleCat.{v} ℤ)).obj W
private abbrev inclusion (W : SimplicialObject (ModuleCat.{v} ℤ)) (n : ℕ) :=
  (inclusionOfMooreComplexMap W).f n
private abbrev projection (W : SimplicialObject (ModuleCat.{v} ℤ)) (n : ℕ) :=
  (DoldKan.PInftyToNormalizedMooreComplex W).f n

private lemma projection_inclusion (W : SimplicialObject (ModuleCat.{v} ℤ)) (n : ℕ) :
    projection W n ≫ inclusion W n = (DoldKan.PInfty (X := W)).f n := by
  have h := congrArg (fun z => z.f n)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap W)
  exact h

private lemma projection_zero (W : SimplicialObject (ModuleCat.{v} ℤ)) :
    projection W 0 ≫ inclusion W 0 = 𝟙 (W.obj (op ⦋0⦌)) :=
  (projection_inclusion W 0).trans (DoldKan.PInfty_f_0 (X := W))

private lemma projection_one (W : SimplicialObject (ModuleCat.{v} ℤ)) :
    projection W 1 ≫ inclusion W 1 =
      𝟙 (W.obj (op ⦋1⦌)) - W.δ (1 : Fin 2) ≫ W.σ (0 : Fin 1) := by
  have hv : DoldKan.HigherFacesVanish 0 (𝟙 (W.obj (op ⦋1⦌))) := by
    intro j hj
    omega
  have hh := hv.comp_Hσ_eq (a := 0) rfl
  have hh' : (DoldKan.Hσ (X := W) 0).f 1 =
      -(W.δ (1 : Fin 2) ≫ W.σ (0 : Fin 1)) := by
    simpa only [Category.id_comp, Preadditive.neg_comp] using hh
  rw [projection_inclusion, DoldKan.PInfty_f, DoldKan.P_succ, DoldKan.P_zero]
  simp only [Category.id_comp, HomologicalComplex.add_f_apply, HomologicalComplex.id_f,
    hh', sub_eq_add_neg]

private abbrev tensor (M : ModuleCat.{v} ℤ) : C ⥤ ModuleCat.{v} ℤ :=
  (ModuleCat.tensorBifunctorAt.{0, v, 0} ℤ).obj M
private abbrev TX (M : ModuleCat.{v} ℤ) := X ⋙ tensor M
private abbrev TY (M : ModuleCat.{v} ℤ) := Y ⋙ tensor M
private abbrev HM (M : ModuleCat.{v} ℤ) := H.whiskerRight (tensor M)
private abbrev unit (M : ModuleCat.{v} ℤ) (m : M) : (moore (TX M)).X 0 :=
  (projection (TX M) 0).hom (m ⊗ₜ[ℤ] rawPoint)
private abbrev edge (M : ModuleCat.{v} ℤ) (m : M) : (moore (TY M)).X 1 :=
  (projection (TY M) 1).hom (m ⊗ₜ[ℤ] rawEdge)
private abbrev vertex (M : ModuleCat.{v} ℤ) (m : M) (x : Y.obj (op ⦋0⦌)) :=
  (projection (TY M) 0).hom (m ⊗ₜ[ℤ] x)

private lemma unit_inclusion (M : ModuleCat.{v} ℤ) (m : M) :
    (inclusion (TX M) 0).hom (unit M m) = m ⊗ₜ[ℤ] rawPoint := by
  have h := congrArg (fun f => f.hom (m ⊗ₜ[ℤ] rawPoint)) (projection_zero (TX M))
  exact h

private lemma edge_inclusion (M : ModuleCat.{v} ℤ) (m : M) :
    (inclusion (TY M) 1).hom (edge M m) =
      m ⊗ₜ[ℤ] rawEdge - m ⊗ₜ[ℤ] rawDegenerate := by
  have h := congrArg (fun f => f.hom (m ⊗ₜ[ℤ] rawEdge)) (projection_one (TY M))
  change (inclusion (TY M) 1).hom (edge M m) =
    m ⊗ₜ[ℤ] rawEdge - ((TY M).δ (1 : Fin 2) ≫ (TY M).σ (0 : Fin 1)).hom
      (m ⊗ₜ[ℤ] rawEdge) at h
  have ht : ((TY M).δ (1 : Fin 2) ≫ (TY M).σ (0 : Fin 1)).hom
      (m ⊗ₜ[ℤ] rawEdge) = m ⊗ₜ[ℤ] rawDegenerate := by
    change (ModuleCat.tensorHomAt ℤ (𝟙 M) (Y.σ (0 : Fin 1))).hom
      ((ModuleCat.tensorHomAt ℤ (𝟙 M) (Y.δ (1 : Fin 2))).hom
        (m ⊗ₜ[ℤ] rawEdge)) = _
    rw [ModuleCat.tensorHomAt_tmul, ModuleCat.id_apply, edge_face_one,
      ModuleCat.tensorHomAt_tmul, ModuleCat.id_apply]
  exact h.trans (congrArg (fun z => m ⊗ₜ[ℤ] rawEdge - z) ht)

private lemma normalized_prism (M : ModuleCat.{v} ℤ) (m : M) :
    ((HM M).toNormalizedChainHomotopy.hom 0 1).hom (unit M m) = -edge M m := by
  have ha : (HM M).toChainHomotopy.hom 0 1 = -(HM M).h (0 : Fin 1) := by
    rw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
    simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  have hp : ((HM M).h (0 : Fin 1)).hom (m ⊗ₜ[ℤ] rawPoint) = m ⊗ₜ[ℤ] rawEdge := by
    change (ModuleCat.tensorHomAt ℤ (𝟙 M) (H.h (0 : Fin 1))).hom
      (m ⊗ₜ[ℤ] rawPoint) = _
    rw [ModuleCat.tensorHomAt_tmul, ModuleCat.id_apply, prism_raw]
  rw [SimplicialObject.Homotopy.toNormalizedChainHomotopy_hom, ha]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg,
    LinearMap.neg_apply, unit_inclusion, hp, map_neg]

private def edgeCoordinate : Y.obj (op ⦋1⦌) ⟶ Z :=
  ModuleCat.freeDesc (R := ℤ) (↾fun s => if s = edgeSimplex then (1 : ℤ) else 0)

private lemma coordinate_edge : edgeCoordinate.hom rawEdge = 1 := by
  rw [ModuleCat.freeDesc_apply]
  simp only [if_pos rfl]

private lemma coordinate_degenerate : edgeCoordinate.hom rawDegenerate = 0 := by
  have hd : Interval.σ (0 : Fin 1) firstVertex =
      SSet.stdSimplex.objMk₁ (2 : Fin 3) :=
    SSet.stdSimplex.σ_objMk₁_of_lt (1 : Fin 2) (0 : Fin 1) (by decide)
  have hn : Interval.σ (0 : Fin 1) firstVertex ≠ edgeSimplex := by
    intro h
    have h' := congrArg (fun s : Interval.obj (op ⦋1⦌) => s (1 : Fin 2)) (hd.symm.trans h)
    change (0 : Fin 2) = 1 at h'
    norm_num at h'
  change edgeCoordinate.hom ((F.map (Interval.σ (0 : Fin 1))).hom
    (ModuleCat.freeMk (R := ℤ) firstVertex)) = _
  rw [ModuleCat.free_map_apply, ModuleCat.freeDesc_apply]
  exact if_neg hn

private def readRaw : (TY Z).obj (op ⦋1⦌) →ₗ[ℤ] ℤ :=
  edgeCoordinate.hom.comp (TensorProduct.lid ℤ (Y.obj (op ⦋1⦌))).toLinearMap
private def readMoore : (moore (TY Z)).X 1 →ₗ[ℤ] ℤ :=
  readRaw.comp (inclusion (TY Z) 1).hom

private lemma edge_value : readMoore (edge Z 1) = 1 := by
  change readRaw ((inclusion (TY Z) 1).hom (edge Z 1)) = _
  rw [edge_inclusion, map_sub]
  change edgeCoordinate.hom ((TensorProduct.lid ℤ _)(1 ⊗ₜ[ℤ] rawEdge)) -
    edgeCoordinate.hom ((TensorProduct.lid ℤ _)(1 ⊗ₜ[ℤ] rawDegenerate)) = _
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, one_smul,
    coordinate_edge, coordinate_degenerate, sub_zero]

example : ((moore (TY Z)).d 1 0).hom (edge Z 1) =
    vertex Z 1 rawLast - vertex Z 1 rawFirst := by
  have hd : ((alternatingFaceMapComplex C).obj (TY Z)).d 1 0 =
      (TY Z).δ (0 : Fin 2) - (TY Z).δ (1 : Fin 2) := by
    rw [AlternatingFaceMapComplex.obj_d_eq, Fin.sum_univ_two]
    norm_num
  have hv : (((alternatingFaceMapComplex C).obj (TY Z)).d 1 0).hom
      ((1 : ℤ) ⊗ₜ[ℤ] rawEdge) = 1 ⊗ₜ[ℤ] rawLast - 1 ⊗ₜ[ℤ] rawFirst := by
    rw [hd, ModuleCat.hom_sub, LinearMap.sub_apply]
    change (ModuleCat.tensorHomAt ℤ (𝟙 Z) (Y.δ (0 : Fin 2))).hom (1 ⊗ₜ[ℤ] rawEdge) -
      (ModuleCat.tensorHomAt ℤ (𝟙 Z) (Y.δ (1 : Fin 2))).hom (1 ⊗ₜ[ℤ] rawEdge) = _
    rw [ModuleCat.tensorHomAt_tmul, ModuleCat.tensorHomAt_tmul,
      ModuleCat.id_apply, edge_face_zero, edge_face_one]
  have hc := congrArg (fun f => f.hom ((1 : ℤ) ⊗ₜ[ℤ] rawEdge))
    ((DoldKan.PInftyToNormalizedMooreComplex (TY Z)).comm 1 0)
  change (projection (TY Z) 0).hom
      ((((alternatingFaceMapComplex C).obj (TY Z)).d 1 0).hom (1 ⊗ₜ[ℤ] rawEdge)) =
    ((moore (TY Z)).d 1 0).hom (edge Z 1) at hc
  exact hc.symm.trans ((congrArg (projection (TY Z) 0).hom hv).trans
    ((projection (TY Z) 0).hom.map_sub _ _))

example : ((H.toNormalizedChainHomotopy).hom 0 1).hom
    ((projection X 0).hom rawPoint) = -(projection Y 1).hom rawEdge := by
  have hi := congrArg (fun f => f.hom rawPoint) (projection_zero X)
  change (inclusion X 0).hom ((projection X 0).hom rawPoint) = rawPoint at hi
  have ha : H.toChainHomotopy.hom 0 1 = -H.h (0 : Fin 1) := by
    rw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
    simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  rw [SimplicialObject.Homotopy.toNormalizedChainHomotopy_hom, ha]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg,
    LinearMap.neg_apply, hi, prism_raw, map_neg]

example : readMoore (((HM Z).toNormalizedChainHomotopy.hom 0 1).hom (unit Z 1)) = -1 := by
  rw [normalized_prism, map_neg, edge_value]

example : ((HM Z).toNormalizedChainHomotopy.hom 0 1).hom (unit Z 1) ≠ 0 := by
  intro h
  have hv := congrArg readMoore h
  rw [normalized_prism, map_neg, edge_value, map_zero] at hv
  norm_num at hv

private lemma lifted_projection (W : SimplicialObject C) (n : ℕ) :
    projection (W ⋙ tensor LZ) n ≫
      (ModuleCat.SimplicialCoefficientLift.normalizedIso.{0, 0, 0, 1} ℤ Z W).hom.f n =
    (ModuleCat.SimplicialCoefficientLift.tensorIso.{0, 0, 0, 1} ℤ Z (W.obj (op ⦋n⦌))).hom ≫
      U.map (projection (W ⋙ tensor Z) n) := by
  let s := Functor.whiskerLeft W
    (ModuleCat.SimplicialCoefficientLift.tensorFunctorIso.{0, 0, 0, 1} ℤ Z).hom
  let e := (NormalizedQuotient.mooreCompMapIso U).app (W ⋙ tensor Z)
  let N := normalizedMooreComplex (ModuleCat.{1} ℤ)
  have hs := congrArg (fun f => f.f n)
    (DoldKan.PInftyToNormalizedMooreComplex_naturality s)
  change s.app (op ⦋n⦌) ≫ projection ((W ⋙ tensor Z) ⋙ U) n =
    projection (W ⋙ tensor LZ) n ≫ (N.map s).f n at hs
  have he := congrArg (fun f => f.f n)
    (NormalizedQuotient.mooreCompMapIso_projection U (W ⋙ tensor Z))
  change U.map (projection (W ⋙ tensor Z) n) ≫ e.hom.f n =
    𝟙 _ ≫ projection ((W ⋙ tensor Z) ⋙ U) n at he
  rw [Category.id_comp] at he
  have hei : e.hom.f n ≫ e.inv.f n = 𝟙 _ :=
    congrArg (fun f => f.f n) e.hom_inv_id
  change projection (W ⋙ tensor LZ) n ≫ ((N.map s).f n ≫ e.inv.f n) =
    s.app (op ⦋n⦌) ≫ U.map (projection (W ⋙ tensor Z) n)
  calc
    _ = (projection (W ⋙ tensor LZ) n ≫ (N.map s).f n) ≫ e.inv.f n :=
      (Category.assoc _ _ _).symm
    _ = (s.app (op ⦋n⦌) ≫ projection ((W ⋙ tensor Z) ⋙ U) n) ≫ e.inv.f n :=
      congrArg (fun z => z ≫ e.inv.f n) hs.symm
    _ = (s.app (op ⦋n⦌) ≫
        (U.map (projection (W ⋙ tensor Z) n) ≫ e.hom.f n)) ≫ e.inv.f n :=
      congrArg (fun z => (s.app (op ⦋n⦌) ≫ z) ≫ e.inv.f n) he.symm
    _ = _ := by simp only [Category.assoc, hei, Category.comp_id]

private abbrev EX :=
  ModuleCat.SimplicialCoefficientLift.normalizedIso.{0, 0, 0, 1} ℤ Z X
private abbrev EY :=
  ModuleCat.SimplicialCoefficientLift.normalizedIso.{0, 0, 0, 1} ℤ Z Y

private lemma lifted_unit :
    (EX.hom.f 0).hom (unit LZ (ULift.up 1)) = ULift.up (unit Z 1) := by
  have h := congrArg (fun f => f.hom ((ULift.up (1 : ℤ)) ⊗ₜ[ℤ] rawPoint))
    (lifted_projection X 0)
  change (EX.hom.f 0).hom (unit LZ (ULift.up 1)) =
    (U.map (projection (TX Z) 0)).hom
      ((ModuleCat.SimplicialCoefficientLift.tensorIso.{0, 0, 0, 1} ℤ Z
        (X.obj (op ⦋0⦌))).hom.hom ((ULift.up (1 : ℤ)) ⊗ₜ[ℤ] rawPoint)) at h
  rw [ModuleCat.SimplicialCoefficientLift.tensorIso_hom_tmul] at h
  exact h

private lemma lifted_homotopy_value :
    (EY.hom.f 1).hom
      (((HM LZ).toNormalizedChainHomotopy.hom 0 1).hom (unit LZ (ULift.up 1))) =
      ULift.up (-edge Z 1) := by
  have h := congrArg (fun f => f.hom (unit LZ (ULift.up 1)))
    (ModuleCat.SimplicialCoefficientLift.normalizedIso_homotopy.{0, 0, 0, 1} ℤ Z H 0 1)
  change (EY.hom.f 1).hom
      (((HM LZ).toNormalizedChainHomotopy.hom 0 1).hom (unit LZ (ULift.up 1))) =
    (U.map ((HM Z).toNormalizedChainHomotopy.hom 0 1)).hom
      ((EX.hom.f 0).hom (unit LZ (ULift.up 1))) at h
  rw [lifted_unit] at h
  change (EY.hom.f 1).hom
      (((HM LZ).toNormalizedChainHomotopy.hom 0 1).hom (unit LZ (ULift.up 1))) =
    ULift.up (((HM Z).toNormalizedChainHomotopy.hom 0 1).hom (unit Z 1)) at h
  exact h.trans (congrArg ULift.up (normalized_prism Z 1))

private def readLifted : (moore (TY LZ)).X 1 →ₗ[ℤ] ℤ :=
  readMoore.comp ((ULift.moduleEquiv : ULift.{1} ((moore (TY Z)).X 1) ≃ₗ[ℤ]
    (moore (TY Z)).X 1).toLinearMap.comp (EY.hom.f 1).hom)

private lemma lifted_value :
    readLifted (((HM LZ).toNormalizedChainHomotopy.hom 0 1).hom (unit LZ (ULift.up 1))) =
      -1 := by
  change readMoore (((EY.hom.f 1).hom
    (((HM LZ).toNormalizedChainHomotopy.hom 0 1).hom (unit LZ (ULift.up 1)))).down) = _
  rw [lifted_homotopy_value]
  exact (readMoore.map_neg _).trans (congrArg Neg.neg edge_value)

example : (EY.hom.f 1).hom
    (((HM LZ).toNormalizedChainHomotopy.hom 0 1).hom (unit LZ (ULift.up 1))) =
    ULift.up (-edge Z 1) := lifted_homotopy_value

private def doubleLift : ℤ →ₗ[ℤ] ULift.{1} ℤ :=
  (ULift.moduleEquiv : ULift.{1} ℤ ≃ₗ[ℤ] ℤ).symm.toLinearMap.comp
    ((2 : ℤ) • LinearMap.id)
private def doubleCoefficient : LZ ⟶ LZ :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : LZ →ₗ[ℤ] LZ))
private abbrev coefficient (W : SimplicialObject C) :=
  ((ModuleCat.SimplicialCoefficientFamilies.normalized.{0, 0, 1} ℤ).obj W).map
    doubleCoefficient

example (x : ℤ) : doubleCoefficient.hom (ULift.up x) = doubleLift x ∧
    doubleLift x = ULift.up (2 * x) := by
  refine ⟨rfl, ?_⟩
  change ULift.up ((2 : ℤ) • x) = ULift.up (2 * x)
  rw [smul_eq_mul]

private lemma coefficient_unit :
    ((coefficient X).f 0).hom (unit LZ (ULift.up 1)) = (2 : ℤ) • unit LZ (ULift.up 1) := by
  let t := Functor.whiskerLeft X
    ((ModuleCat.tensorBifunctorAt.{0, 1, 0} ℤ).map doubleCoefficient)
  have h := congrArg (fun f => f.hom ((ULift.up (1 : ℤ)) ⊗ₜ[ℤ] rawPoint))
    (congrArg (fun f => f.f 0) (DoldKan.PInftyToNormalizedMooreComplex_naturality t))
  change (projection (TX LZ) 0).hom
      ((ModuleCat.tensorHomAt ℤ doubleCoefficient (𝟙 (X.obj (op ⦋0⦌)))).hom
        ((ULift.up (1 : ℤ)) ⊗ₜ[ℤ] rawPoint)) =
    ((coefficient X).f 0).hom (unit LZ (ULift.up 1)) at h
  have hr : (ModuleCat.tensorHomAt ℤ doubleCoefficient (𝟙 (X.obj (op ⦋0⦌)))).hom
      ((ULift.up (1 : ℤ)) ⊗ₜ[ℤ] rawPoint) =
      (2 : ℤ) • ((ULift.up (1 : ℤ)) ⊗ₜ[ℤ] rawPoint) := by
    rw [ModuleCat.tensorHomAt_tmul, ModuleCat.id_apply]
    change ((2 : ℤ) • (ULift.up (1 : ℤ))) ⊗ₜ[ℤ] rawPoint = _
    exact (TensorProduct.smul_tmul' _ _ _).symm
  exact h.symm.trans ((congrArg (projection (TX LZ) 0).hom hr).trans
    ((projection (TX LZ) 0).hom.map_smul _ _))

example : (HM LZ).toNormalizedChainHomotopy.hom 0 1 ≫ (coefficient Y).f 1 =
    (coefficient X).f 0 ≫ (HM LZ).toNormalizedChainHomotopy.hom 0 1 :=
  SimplicialObject.Homotopy.normalizedFamilyHom_naturality
    (ModuleCat.tensorBifunctorAt.{0, 1, 0} ℤ) H doubleCoefficient 0 1

example : readLifted (((coefficient Y).f 1).hom
    (((HM LZ).toNormalizedChainHomotopy.hom 0 1).hom (unit LZ (ULift.up 1)))) = -2 := by
  have h := congrArg (fun f => f.hom (unit LZ (ULift.up 1)))
    (ModuleCat.SimplicialCoefficientFamilies.homotopy_naturality.{0, 0, 1}
      ℤ H doubleCoefficient 0 1)
  change ((coefficient Y).f 1).hom
      (((HM LZ).toNormalizedChainHomotopy.hom 0 1).hom (unit LZ (ULift.up 1))) =
    ((HM LZ).toNormalizedChainHomotopy.hom 0 1).hom
      (((coefficient X).f 0).hom (unit LZ (ULift.up 1))) at h
  rw [h, coefficient_unit, map_smul, map_smul, lifted_value]
  norm_num

example : readLifted (((HM LZ).toNormalizedChainHomotopy.hom 0 1).hom
    (((coefficient X).f 0).hom (unit LZ (ULift.up 1)))) = -2 := by
  rw [coefficient_unit, map_smul, map_smul, lifted_value]
  norm_num

end MathlibExtTest.Algebra.Homology.NormalizedSimplicialCoefficientHomotopyTests

end
