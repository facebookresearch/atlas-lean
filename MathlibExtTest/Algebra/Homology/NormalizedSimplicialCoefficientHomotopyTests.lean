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

private def leftEndpoint : Point ⟶ Interval :=
  SSet.ι₀ ≫ CartesianMonoidalCategory.snd Point Interval
private def rightEndpoint : Point ⟶ Interval :=
  SSet.ι₁ ≫ CartesianMonoidalCategory.snd Point Interval

private def intervalHomotopy : SSet.Homotopy leftEndpoint rightEndpoint where
  h := CartesianMonoidalCategory.snd Point Interval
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

private abbrev moore (W : SimplicialObject (ModuleCat.{v} ℤ)) :
    ChainComplex (ModuleCat.{v} ℤ) ℕ :=
  (normalizedMooreComplex (ModuleCat.{v} ℤ)).obj W
private abbrev inclusion (W : SimplicialObject (ModuleCat.{v} ℤ)) (n : ℕ) :
    (moore W).X n ⟶ W.obj (op ⦋n⦌) :=
  (inclusionOfMooreComplexMap W).f n
private abbrev projection (W : SimplicialObject (ModuleCat.{v} ℤ)) (n : ℕ) :
    W.obj (op ⦋n⦌) ⟶ (moore W).X n :=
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
  change (𝟙 (W.obj (op ⦋1⦌))) ≫
      (show W.obj (op ⦋1⦌) ⟶ W.obj (op ⦋1⦌) from (DoldKan.Hσ (X := W) 0).f 1) =
    -𝟙 (W.obj (op ⦋1⦌)) ≫ W.δ (1 : Fin 2) ≫ W.σ (0 : Fin 1) at hh
  have hh' : (show W.obj (op ⦋1⦌) ⟶ W.obj (op ⦋1⦌) from (DoldKan.Hσ (X := W) 0).f 1) =
      -(W.δ (1 : Fin 2) ≫ W.σ (0 : Fin 1)) := by
    simpa only [Category.id_comp, Preadditive.neg_comp] using hh
  have hp := projection_inclusion W 1
  rw [DoldKan.PInfty_f, DoldKan.P_succ, DoldKan.P_zero] at hp
  change projection W 1 ≫ inclusion W 1 = 𝟙 (W.obj (op ⦋1⦌)) +
    (show W.obj (op ⦋1⦌) ⟶ W.obj (op ⦋1⦌) from (DoldKan.Hσ (X := W) 0).f 1) at hp
  exact hp.trans ((congrArg (fun z => 𝟙 (W.obj (op ⦋1⦌)) + z) hh').trans
    ((sub_eq_add_neg _ _).symm))

private abbrev tensor (M : ModuleCat.{v} ℤ) : C ⥤ ModuleCat.{v} ℤ :=
  (ModuleCat.tensorBifunctorAt.{0, v, 0} ℤ).obj M
private abbrev TX (M : ModuleCat.{v} ℤ) : SimplicialObject (ModuleCat.{v} ℤ) := X ⋙ tensor M
private abbrev TY (M : ModuleCat.{v} ℤ) : SimplicialObject (ModuleCat.{v} ℤ) := Y ⋙ tensor M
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
  let a : (TY M).obj (op ⦋1⦌) := m ⊗ₜ[ℤ] rawEdge
  let b : (TY M).obj (op ⦋1⦌) := m ⊗ₜ[ℤ] rawDegenerate
  let t : (TY M).obj (op ⦋1⦌) ⟶ (TY M).obj (op ⦋1⦌) :=
    (TY M).δ (1 : Fin 2) ≫ (TY M).σ (0 : Fin 1)
  let identity : ModuleCat.Hom ((TY M).obj (op ⦋1⦌)) ((TY M).obj (op ⦋1⦌)) := 𝟙 _
  have h : (inclusion (TY M) 1).hom (edge M m) =
      (𝟙 ((TY M).obj (op ⦋1⦌)) - t).hom a :=
    congrArg (fun f => f.hom a) (projection_one (TY M))
  have ht : t.hom a = b := by
    change (ModuleCat.tensorHomAt ℤ (𝟙 M) (Y.σ (0 : Fin 1))).hom
      ((ModuleCat.tensorHomAt ℤ (𝟙 M) (Y.δ (1 : Fin 2))).hom
        (m ⊗ₜ[ℤ] rawEdge)) = _
    rw [ModuleCat.tensorHomAt_tmul, ModuleCat.id_apply, edge_face_one,
      ModuleCat.tensorHomAt_tmul, ModuleCat.id_apply]
  have hs := congrArg (fun u => u a)
    (ModuleCat.hom_sub identity t)
  have hp := LinearMap.sub_apply identity.hom t.hom a
  have hi : identity.hom a = a := ModuleCat.id_apply _ a
  exact h.trans (hs.trans (hp.trans
    (congrArg₂ (fun x y : (TY M).obj (op ⦋1⦌) => x - y) hi ht)))

private lemma normalized_at_projection
    {W V : SimplicialObject (ModuleCat.{v} ℤ)} {f g : W ⟶ V}
    (J : SimplicialObject.Homotopy f g) (a : W.obj (op ⦋0⦌)) (b : V.obj (op ⦋1⦌))
    (hab : (J.h (0 : Fin 1)).hom a = b) :
    (J.toNormalizedChainHomotopy.hom 0 1).hom ((projection W 0).hom a) =
      -(projection V 1).hom b := by
  have ha : (show W.obj (op ⦋0⦌) ⟶ V.obj (op ⦋1⦌) from
      J.toChainHomotopy.hom 0 1) = -J.h (0 : Fin 1) := by
    dsimp only [SimplicialObject.Homotopy.toChainHomotopy]
    let q (i : Fin 1) : ModuleCat.Hom (W.obj (op ⦋0⦌)) (V.obj (op ⦋1⦌)) := J.h i
    have hsum : (∑ i : Fin 1, (-1 : ℤ) ^ i.val • q i) = q 0 := by
      have h := Fin.sum_univ_one (fun i : Fin 1 => (-1 : ℤ) ^ i.val • q i)
      have hunit : (1 : ℤ) • q 0 = q 0 := one_smul ℤ (q 0)
      exact h.trans hunit
    exact (SimplicialObject.Homotopy.ToChainHomotopy.hom_eq J 0).trans
      (congrArg Neg.neg hsum)
  have hi : (inclusion W 0).hom ((projection W 0).hom a) = a :=
    congrArg (fun z => z.hom a) (projection_zero W)
  have hh := congrArg (fun z => z.hom ((projection W 0).hom a))
    (SimplicialObject.Homotopy.toNormalizedChainHomotopy_hom J 0 1)
  change (J.toNormalizedChainHomotopy.hom 0 1).hom ((projection W 0).hom a) =
    (projection V 1).hom ((J.toChainHomotopy.hom 0 1).hom
      ((inclusion W 0).hom ((projection W 0).hom a))) at hh
  have hv : (J.toChainHomotopy.hom 0 1).hom a = -b :=
    (congrArg (fun z => z.hom a) ha).trans (congrArg Neg.neg hab)
  exact hh.trans ((congrArg (projection V 1).hom
    ((congrArg (J.toChainHomotopy.hom 0 1).hom hi).trans hv)).trans
      ((projection V 1).hom.map_neg b))

private lemma normalized_prism (M : ModuleCat.{v} ℤ) (m : M) :
    ((HM M).toNormalizedChainHomotopy.hom 0 1).hom (unit M m) = -edge M m := by
  have hp : ((HM M).h (0 : Fin 1)).hom (m ⊗ₜ[ℤ] rawPoint) = m ⊗ₜ[ℤ] rawEdge := by
    change (ModuleCat.tensorHomAt ℤ (𝟙 M) (H.h (0 : Fin 1))).hom
      (m ⊗ₜ[ℤ] rawPoint) = _
    rw [ModuleCat.tensorHomAt_tmul, ModuleCat.id_apply, prism_raw]
  exact normalized_at_projection (HM M) (m ⊗ₜ[ℤ] rawPoint) (m ⊗ₜ[ℤ] rawEdge) hp

private def edgeCoordinate : Y.obj (op ⦋1⦌) ⟶ Z :=
  ModuleCat.freeDesc (R := ℤ) (↾fun s => if s = edgeSimplex then (1 : ℤ) else 0)

private lemma coordinate_edge : edgeCoordinate.hom rawEdge = 1 := by
  have h : edgeCoordinate.hom rawEdge =
      (if edgeSimplex = edgeSimplex then (1 : ℤ) else 0) :=
    ModuleCat.freeDesc_apply (R := ℤ) (X := Interval.obj (op ⦋1⦌)) (M := Z)
      (↾fun s => if s = edgeSimplex then (1 : ℤ) else 0) edgeSimplex
  exact h.trans (if_pos rfl)

private lemma coordinate_degenerate : edgeCoordinate.hom rawDegenerate = 0 := by
  have hd : Interval.σ (0 : Fin 1) firstVertex =
      SSet.stdSimplex.objMk₁ (2 : Fin 3) :=
    SSet.stdSimplex.σ_objMk₁_of_lt (1 : Fin 2) (0 : Fin 1) (by decide)
  have hn : Interval.σ (0 : Fin 1) firstVertex ≠ edgeSimplex := by
    intro h
    have h' := congrArg (fun s : Interval.obj (op ⦋1⦌) => s (1 : Fin 2)) (hd.symm.trans h)
    change (0 : Fin 2) = 1 at h'
    norm_num at h'
  have hm := ModuleCat.free_map_apply (R := ℤ) (Interval.σ (0 : Fin 1)) firstVertex
  have hc : edgeCoordinate.hom
      (ModuleCat.freeMk (R := ℤ) (Interval.σ (0 : Fin 1) firstVertex)) =
      (if Interval.σ (0 : Fin 1) firstVertex = edgeSimplex then (1 : ℤ) else 0) :=
    ModuleCat.freeDesc_apply (R := ℤ) (X := Interval.obj (op ⦋1⦌)) (M := Z)
      (↾fun s => if s = edgeSimplex then (1 : ℤ) else 0)
      (Interval.σ (0 : Fin 1) firstVertex)
  exact (congrArg edgeCoordinate.hom hm).trans (hc.trans (if_neg hn))

private def readRaw : (TY Z).obj (op ⦋1⦌) →ₗ[ℤ] ℤ :=
  edgeCoordinate.hom.comp (TensorProduct.lid ℤ (Y.obj (op ⦋1⦌))).toLinearMap
private def readMoore : (moore (TY Z)).X 1 →ₗ[ℤ] ℤ :=
  readRaw.comp (inclusion (TY Z) 1).hom

private lemma edge_value : readMoore (edge Z 1) = 1 := by
  let a : (TY Z).obj (op ⦋1⦌) := (1 : ℤ) ⊗ₜ[ℤ] rawEdge
  let b : (TY Z).obj (op ⦋1⦌) := (1 : ℤ) ⊗ₜ[ℤ] rawDegenerate
  have ha : readRaw a = 1 := by
    change edgeCoordinate.hom ((TensorProduct.lid ℤ _) (1 ⊗ₜ[ℤ] rawEdge)) = _
    rw [TensorProduct.lid_tmul]
    exact (congrArg edgeCoordinate.hom (one_smul ℤ rawEdge)).trans coordinate_edge
  have hb : readRaw b = 0 := by
    change edgeCoordinate.hom ((TensorProduct.lid ℤ _) (1 ⊗ₜ[ℤ] rawDegenerate)) = _
    rw [TensorProduct.lid_tmul]
    exact (congrArg edgeCoordinate.hom (one_smul ℤ rawDegenerate)).trans coordinate_degenerate
  change readRaw ((inclusion (TY Z) 1).hom (edge Z 1)) = _
  exact (congrArg readRaw (edge_inclusion Z 1)).trans
    ((readRaw.map_sub a b).trans
      ((congrArg₂ (fun x y : ℤ => x - y) ha hb).trans (sub_zero _)))

example : ((moore (TY Z)).d 1 0).hom (edge Z 1) =
    vertex Z 1 rawLast - vertex Z 1 rawFirst := by
  have hd : ((alternatingFaceMapComplex C).obj (TY Z)).d 1 0 =
      (TY Z).δ (0 : Fin 2) - (TY Z).δ (1 : Fin 2) := by
    let q (i : Fin 2) : ModuleCat.Hom ((TY Z).obj (op ⦋1⦌)) ((TY Z).obj (op ⦋0⦌)) :=
      (TY Z).δ i
    have hsum : (∑ i : Fin 2, (-1 : ℤ) ^ i.val • q i) = q 0 - q 1 := by
      have h := Fin.sum_univ_two (fun i : Fin 2 => (-1 : ℤ) ^ i.val • q i)
      have h₀ : (1 : ℤ) • q 0 = q 0 := one_smul ℤ (q 0)
      have h₁ : (-1 : ℤ) • q 1 = -q 1 := neg_one_smul ℤ (q 1)
      exact h.trans ((congrArg₂ (fun a b => a + b) h₀ h₁).trans
        ((sub_eq_add_neg _ _).symm))
    have h := AlternatingFaceMapComplex.obj_d_eq (TY Z) 0
    exact h.trans hsum
  have hv : (((alternatingFaceMapComplex C).obj (TY Z)).d 1 0).hom
      ((1 : ℤ) ⊗ₜ[ℤ] rawEdge) = 1 ⊗ₜ[ℤ] rawLast - 1 ⊗ₜ[ℤ] rawFirst := by
    let a : (TY Z).obj (op ⦋1⦌) := (1 : ℤ) ⊗ₜ[ℤ] rawEdge
    let b : (TY Z).obj (op ⦋0⦌) := (1 : ℤ) ⊗ₜ[ℤ] rawLast
    let c : (TY Z).obj (op ⦋0⦌) := (1 : ℤ) ⊗ₜ[ℤ] rawFirst
    let d₀ : (TY Z).obj (op ⦋1⦌) ⟶ (TY Z).obj (op ⦋0⦌) := (TY Z).δ (0 : Fin 2)
    let d₁ : (TY Z).obj (op ⦋1⦌) ⟶ (TY Z).obj (op ⦋0⦌) := (TY Z).δ (1 : Fin 2)
    have h₀ : d₀.hom a = b := by
      have h := ModuleCat.tensorHomAt_tmul (R := ℤ) (𝟙 Z) (Y.δ (0 : Fin 2))
        (1 : ℤ) rawEdge
      exact h.trans (congrArg₂ (fun m : Z => fun x : Y.obj (op ⦋0⦌) => m ⊗ₜ[ℤ] x)
        (ModuleCat.id_apply Z 1) edge_face_zero)
    have h₁ : d₁.hom a = c := by
      have h := ModuleCat.tensorHomAt_tmul (R := ℤ) (𝟙 Z) (Y.δ (1 : Fin 2))
        (1 : ℤ) rawEdge
      exact h.trans (congrArg₂ (fun m : Z => fun x : Y.obj (op ⦋0⦌) => m ⊗ₜ[ℤ] x)
        (ModuleCat.id_apply Z 1) edge_face_one)
    have hm := congrArg (fun f => f.hom a) hd
    have hs := congrArg (fun u => u a) (ModuleCat.hom_sub d₀ d₁)
    have hp := LinearMap.sub_apply d₀.hom d₁.hom a
    exact hm.trans (hs.trans (hp.trans
      (congrArg₂ (fun x y : (TY Z).obj (op ⦋0⦌) => x - y) h₀ h₁)))
  have hc := congrArg (fun f => f.hom ((1 : ℤ) ⊗ₜ[ℤ] rawEdge))
    ((DoldKan.PInftyToNormalizedMooreComplex (TY Z)).comm 1 0)
  change ((moore (TY Z)).d 1 0).hom (edge Z 1) =
    (projection (TY Z) 0).hom
      ((((alternatingFaceMapComplex C).obj (TY Z)).d 1 0).hom (1 ⊗ₜ[ℤ] rawEdge)) at hc
  exact hc.trans ((congrArg (projection (TY Z) 0).hom hv).trans
    ((projection (TY Z) 0).hom.map_sub _ _))

example : ((H.toNormalizedChainHomotopy).hom 0 1).hom
    ((projection X 0).hom rawPoint) = -(projection Y 1).hom rawEdge :=
  normalized_at_projection H rawPoint rawEdge prism_raw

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
    _ = s.app (op ⦋n⦌) ≫
        ((U.map (projection (W ⋙ tensor Z) n) ≫ e.hom.f n) ≫ e.inv.f n) :=
      Category.assoc (s.app (op ⦋n⦌))
        (U.map (projection (W ⋙ tensor Z) n) ≫ e.hom.f n) (e.inv.f n)
    _ = s.app (op ⦋n⦌) ≫
        (U.map (projection (W ⋙ tensor Z) n) ≫ (e.hom.f n ≫ e.inv.f n)) :=
      congrArg (fun z => s.app (op ⦋n⦌) ≫ z)
        (Category.assoc (U.map (projection (W ⋙ tensor Z) n)) (e.hom.f n) (e.inv.f n))
    _ = s.app (op ⦋n⦌) ≫ (U.map (projection (W ⋙ tensor Z) n) ≫ 𝟙 _) :=
      congrArg (fun z => s.app (op ⦋n⦌) ≫ (U.map (projection (W ⋙ tensor Z) n) ≫ z)) hei
    _ = _ := congrArg (fun z => s.app (op ⦋n⦌) ≫ z)
      (Category.comp_id (U.map (projection (W ⋙ tensor Z) n)))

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

private def readLifted : (moore (TY LZ)).X 1 →+ ℤ where
  toFun z := readMoore (((EY.hom.f 1).hom z).down)
  map_zero' := by
    have h := congrArg (fun z : U.obj ((moore (TY Z)).X 1) => readMoore z.down)
      (EY.hom.f 1).hom.map_zero
    exact h.trans readMoore.map_zero
  map_add' z w := by
    have h := congrArg (fun z : U.obj ((moore (TY Z)).X 1) => readMoore z.down)
      ((EY.hom.f 1).hom.map_add z w)
    exact h.trans
      (readMoore.map_add (((EY.hom.f 1).hom z).down) (((EY.hom.f 1).hom w).down))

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
private def doubleCoefficient : LZ ⟶ LZ := 𝟙 LZ + 𝟙 LZ
private abbrev coefficient (W : SimplicialObject C) :=
  ((ModuleCat.SimplicialCoefficientFamilies.normalized.{0, 0, 1} ℤ).obj W).map
    doubleCoefficient

example (x : ℤ) : doubleCoefficient.hom (ULift.up x) = doubleLift x ∧
    doubleLift x = ULift.up (2 * x) := by
  have hx : doubleLift x = ULift.up (2 * x) := by
    change ULift.up ((2 : ℤ) • x) = ULift.up (2 * x)
    rw [smul_eq_mul]
  refine ⟨?_, hx⟩
  change ULift.up (x + x) = doubleLift x
  exact (congrArg ULift.up (two_mul x).symm).trans hx.symm

private lemma coefficient_unit :
    ((coefficient X).f 0).hom (unit LZ (ULift.up 1)) =
      unit LZ (ULift.up 1) + unit LZ (ULift.up 1) := by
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
      ((ULift.up (1 : ℤ)) ⊗ₜ[ℤ] rawPoint) +
        ((ULift.up (1 : ℤ)) ⊗ₜ[ℤ] rawPoint) := by
    have hm := ModuleCat.tensorHomAt_tmul (R := ℤ) doubleCoefficient
      (𝟙 (X.obj (op ⦋0⦌))) (ULift.up (1 : ℤ)) rawPoint
    have hc : doubleCoefficient.hom (ULift.up (1 : ℤ)) =
        (ULift.up (1 : ℤ)) + (ULift.up (1 : ℤ)) := rfl
    rw [hc, ModuleCat.id_apply] at hm
    exact hm.trans (TensorProduct.add_tmul _ _ _)
  exact h.symm.trans ((congrArg (projection (TX LZ) 0).hom hr).trans
    ((projection (TX LZ) 0).hom.map_add _ _))

private lemma doubled_homotopy_value :
    readLifted (((HM LZ).toNormalizedChainHomotopy.hom 0 1).hom
      (unit LZ (ULift.up 1) + unit LZ (ULift.up 1))) = -2 := by
  let a := ((HM LZ).toNormalizedChainHomotopy.hom 0 1).hom (unit LZ (ULift.up 1))
  have h := ((HM LZ).toNormalizedChainHomotopy.hom 0 1).hom.map_add
    (unit LZ (ULift.up 1)) (unit LZ (ULift.up 1))
  have hv : readLifted a = -1 := lifted_value
  exact (congrArg readLifted h).trans
    ((readLifted.map_add a a).trans
      ((congrArg₂ (fun x y : ℤ => x + y) hv hv).trans (by norm_num)))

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
  rw [h, coefficient_unit]
  exact doubled_homotopy_value

example : readLifted (((HM LZ).toNormalizedChainHomotopy.hom 0 1).hom
    (((coefficient X).f 0).hom (unit LZ (ULift.up 1)))) = -2 := by
  rw [coefficient_unit]
  exact doubled_homotopy_value

end MathlibExtTest.Algebra.Homology.NormalizedSimplicialCoefficientHomotopyTests

end
