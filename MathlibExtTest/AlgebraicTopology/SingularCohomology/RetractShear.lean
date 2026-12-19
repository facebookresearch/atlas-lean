/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.RetractShear
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Data.ZMod.Basic
import MathlibExt.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible

/-! # Off-diagonal pullback for two retractions of a three-point pair -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Opposite HomologicalComplex AlgebraicTopology RetractCohomology
open scoped Simplicial
namespace RetractShearTest

-- Take two discrete points and adjoin one isolated point. The two strict retractions send
-- the extra point to different endpoints.
private def pair : TopPair.{0} := TopPair.of (TopCat.ofHom
  (X := Bool) (Y := Bool ⊕ Unit) ⟨Sum.inl, continuous_inl⟩) Topology.IsEmbedding.inl
private def retract (v : Bool) : pair.fst ⟶ pair.snd := TopCat.ofHom
  (X := Bool ⊕ Unit) (Y := Bool) ⟨Sum.elim id (fun _ => v),
    continuous_sum_dom.mpr ⟨continuous_id, continuous_const⟩⟩
private def fixed (v : Bool) : TopCat.Homotopy (pair.map ≫ retract v) (𝟙 pair.snd) :=
  TopCat.Homotopy.refl _

private def weight (q : (TopCat.toSSet.obj pair.snd).π₀) : ZMod 5 :=
  let c := TopCat.zerothHomotopyEquiv.symm q
  let b : ZerothHomotopy Bool → Bool := ZerothHomotopy.lift id (fun _ _ p => by
    simpa only [id_eq, p.source, p.target] using
      TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1)
  if b c then 3 else 1

private def cocycle : (singularIntegralChainFunctor.obj pair.snd).X 0 ⟶ AddCommGrpCat.of (ZMod 5) :=
  SSet.π₀.fromChainComplexXZero (TopCat.toSSet.obj pair.snd) singularIntegralCoefficients ≫
    Sigma.desc (fun q => (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (weight q))

private def a : (singularCohomologyFunctor (AddCommGrpCat.of (ZMod 5)) 0).obj (op pair.snd) :=
  (singularCohomologyZeroIsoKernel _ _).inv ⟨cocycle, by
    change ((TopCat.toSSet.obj pair.snd).chainComplex singularIntegralCoefficients).d 1 0 ≫
      cocycle = 0
    unfold cocycle; rw [← Category.assoc,
      SSet.π₀.d_fromChainComplexXZero (TopCat.toSSet.obj pair.snd) singularIntegralCoefficients 1,
      zero_comp]⟩

private def representative (X : TopCat.{0}) :=
  let C := (singularCochainComplexFunctor (AddCommGrpCat.of (ZMod 5))).obj (op X)
  C.isoHomologyπ₀.inv ≫ C.iCycles 0

private lemma rep_a : representative pair.snd a = cocycle := by
  let C := (singularCochainComplexFunctor (AddCommGrpCat.of (ZMod 5))).obj (op pair.snd)
  let S := C.sc' 0 0 1
  let c := (singularCohomologyZeroIsoKernel (AddCommGrpCat.of (ZMod 5)) pair.snd).hom a
  have ev : c.val = cocycle := by
    unfold c a; rw [Iso.inv_hom_id_apply]
  rw [← ev, ← S.abCyclesIso_inv_apply_iCycles c]
  change _ = S.iCycles (S.abCyclesIso.inv (S.abCyclesIso.hom _))
  rw [Iso.hom_inv_id_apply]
  exact (ConcreteCategory.congr_hom (C.cyclesIsoSc'_hom_iCycles 0 0 1 (by simp) (by simp))
    (C.isoHomologyπ₀.inv a)).symm

private def value
    (c : (singularCohomologyFunctor (AddCommGrpCat.of (ZMod 5)) 0).obj (op pair.fst)) : ZMod 5 :=
  let edge := (TopCat.toSSet.obj pair.fst).ιChainComplex (R := singularIntegralCoefficients)
    (TopCat.toSSetObj₀Equiv.symm (Sum.inr ()))
  (edge ≫ (show (singularIntegralChainFunctor.obj pair.fst).X 0 ⟶ _ from representative pair.fst c))
    (ULift.up 1)

private lemma read_extension (v : Bool) :
    value ((singularCohomologyFunctor (AddCommGrpCat.of (ZMod 5)) 0).map (retract v).op a) =
      if v then 3 else 1 := by
  let f := retract v
  let G := AddCommGrpCat.of (ZMod 5)
  let F := (singularCochainComplexFunctor G).map f.op
  have nat : homologyMap F 0 ≫ representative pair.fst = representative pair.snd ≫ F.f 0 := by
    let C := (singularCochainComplexFunctor G).obj (op pair.snd)
    let D := (singularCochainComplexFunctor G).obj (op pair.fst)
    exact (CochainComplex.isoHomologyπ₀_inv_naturality_assoc F (D.iCycles 0)).trans
      ((congrArg (C.isoHomologyπ₀.inv ≫ ·) (cyclesMap_i F 0)).trans (Category.assoc ..).symm)
  have e := ConcreteCategory.congr_hom nat a
  change representative pair.fst ((singularCohomologyFunctor G 0).map f.op a) =
    (singularIntegralChainFunctor.map f).f 0 ≫ representative pair.snd a at e
  let src := TopCat.toSSet.obj pair.fst
  let dst := TopCat.toSSet.obj pair.snd
  let σ : src _⦋0⦌ := (TopCat.toSSetObj₀Equiv (X := pair.fst)).symm (Sum.inr ())
  let z := singularIntegralCoefficients.{0}
  change (src.ιChainComplex (R := z) σ ≫ representative pair.fst _) _ = _
  rw [e, rep_a]
  change (src.ιChainComplex (R := z) σ ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) z).f 0 ≫
    cocycle) (ULift.up 1) = _
  rw [SSet.ι_chainComplexMap_f_assoc src dst (TopCat.toSSet.map f) z σ cocycle]
  unfold cocycle; rw [SSet.π₀.comp_fromChainComplexXZero_assoc, Sigma.ι_comp_desc]
  cases v <;> rfl

-- Read the sign of the relative correction, not just its nonvanishing.
example :
    let G := AddCommGrpCat.of (ZMod 5)
    let H := singularCohomologyFunctor G 0
    let x := H.map (retract false).op a
    relativePart G pair (retract false) (fixed false) 0 x = 0 ∧
      value (includeRel G pair 0 (relativePart G pair (retract true) (fixed true) 0 x)) = 3 := by
  intro G H x
  refine ⟨ConcreteCategory.congr_hom (extend_part G pair (retract false) (fixed false) 0) a, ?_⟩
  have eq := ConcreteCategory.congr_hom (correction G pair (retract true) (fixed true) 0) x
  change includeRel G pair 0 (relativePart G pair (retract true) (fixed true) 0 x) =
    x - H.map (retract true).op (H.map pair.map.op x) at eq
  have rest : H.map pair.map.op x = a := by
    change H.map pair.map.op (H.map (retract false).op a) = a
    rw [← ConcreteCategory.comp_apply, ← H.map_comp]
    exact ConcreteCategory.congr_hom (H.map_id _) a
  apply (congrArg value eq).trans
  rw [rest]
  have sub (z w : H.obj (op pair.fst)) : value (z - w) = value z - value w := by
    unfold value; simp only [map_sub]; rfl
  rw [sub]; change value (H.map (retract false).op a) - value (H.map (retract true).op a) = _
  rw [read_extension, read_extension]; decide

-- The constant map of the square to one endpoint of its bottom interval is not a strict
-- retraction; the homotopy on the interval still gives the cohomology decomposition.
private def bottom := TopPair.of
  (TopCat.ofHom (X := unitInterval) (Y := unitInterval × unitInterval)
    ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩) (isEmbedding_prodMkLeft 0)

example (G : AddCommGrpCat.{0}) (n : ℕ) :
    let r : bottom.fst ⟶ bottom.snd := TopCat.const (0 : unitInterval)
    bottom.map ≫ r ≠ 𝟙 bottom.snd ∧ Nonempty ((singularCohomologyFunctor G n).obj (op bottom.fst) ≅
      (singularCohomologyFunctor G n).obj (op bottom.snd) ⊞
        (relativeSingularCohomologyFunctor G n).obj (op bottom)) := by
  intro r; constructor
  · intro h
    exact zero_ne_one (congrArg Subtype.val (ConcreteCategory.congr_hom h (1 : unitInterval)))
  · have : ContractibleSpace bottom.snd :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    let h : TopCat.Homotopy (bottom.map ≫ r) (𝟙 bottom.snd) :=
      (ContinuousMap.homotopic_of_contractible_codomain (bottom.map ≫ r).hom
        (ContinuousMap.id bottom.snd)).some
    exact ⟨coordinates G bottom r h n⟩

end RetractShearTest
