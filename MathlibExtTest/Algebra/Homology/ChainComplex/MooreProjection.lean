/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ChainComplex.MooreProjection
import Mathlib.Algebra.Category.Grp.EpiMono

open CategoryTheory Limits HomologicalComplex Opposite ChainComplex.Moore

noncomputable section

namespace MooreProjectionTest

private abbrev Z := AddCommGrpCat.of ℤ
private abbrev down := ComplexShape.down ℕ
private abbrev S (n : ℕ) := (single AddCommGrpCat.{0} down (n + 1)).obj Z
private abbrev D (n : ℕ) := (homCochainComplexFunctor AddCommGrpCat Z).obj (op (S n))
private abbrev qstar (m n : ℕ) := homologyMap
  ((homCochainComplexFunctor AddCommGrpCat Z).map (projection m n).op) (n + 1)

-- Build a cohomology class from the actual cochain, not by inverting the proposed coordinates.
private def cochain (n : ℕ) (k : ℤ) : (D n).X (n + 1) :=
  (singleObjXSelf down (n + 1) Z).hom ≫ AddCommGrpCat.asHom k

private lemma cocycle (n : ℕ) (k : ℤ) : AddCommGrpCat.asHom (cochain n k) ≫
    (D n).d (n + 1) (n + 2) = 0 := by
  apply AddCommGrpCat.int_hom_ext
  change (S n).d (n + 2) (n + 1) ≫ _ = 0
  erw [single_obj_d, zero_comp]

private abbrev cycle (n : ℕ) (k : ℤ) : (D n).cycles (n + 1) :=
  (D n).liftCycles (AddCommGrpCat.asHom (cochain n k)) (n + 2) (by simp) (cocycle n k) (1 : ℤ)
private abbrev cl (n : ℕ) (k : ℤ) := (D n).homologyπ (n + 1) (cycle n k)

private lemma actual_residue (m n : ℕ) (k : ℤ) :
    (topCohomologyIso m n).hom (qstar m n (cl n k)) = (k : ZMod m) := by
  obtain ⟨e, hc, hq⟩ := projection_cohomology_reduction n
  have h := ConcreteCategory.congr_hom (hq m) (cl n k)
  change (topCohomologyIso m n).hom (qstar m n (cl n k)) = ((e.hom (cl n k) : ℤ) : ZMod m) at h
  rw [h]; apply congrArg (fun z : ℤ => (z : ZMod m))
  have hclass := hc (cycle n k)
  have hi := ConcreteCategory.congr_hom ((D n).liftCycles_i (AddCommGrpCat.asHom (cochain n k))
    (n + 2) (by simp) (cocycle n k)) (1 : ℤ)
  change (D n).iCycles (n + 1) (cycle n k) = (1 : ℤ) • cochain n k at hi
  rw [one_smul] at hi
  change e.hom (cl n k) = _ at hclass
  rw [hclass]
  erw [hi]
  change (singleObjXSelf down (n + 1) Z).hom ((singleObjXSelf down (n + 1) Z).inv 1) • k = k
  simp

-- Degree 9, attaching integer 7: a *negative* cocycle value goes to residue four.
example : (topCohomologyIso 7 8).hom (qstar 7 8 (cl 8 (-3))) = (4 : ZMod 7) :=
  (actual_residue 7 8 (-3)).trans (by decide)

-- A composite modulus: the residues detect the exact kernel, not just nonvanishing.
example (k : ℤ) : qstar 6 3 (cl 3 k) = 0 ↔ (6 : ℤ) ∣ k := by
  let e := (topCohomologyIso 6 3).addCommGroupIsoToAddEquiv
  rw [← e.map_eq_zero_iff]; change (topCohomologyIso 6 3).hom (qstar 6 3 (cl 3 k)) = 0 ↔ _
  exact (congrArg (· = 0) (actual_residue 6 3 k)).to_iff.trans
    (ZMod.intCast_zmod_eq_zero_iff_dvd k 6)

-- With attaching integer 1 all top cohomology disappears; with 0 it retains the integer.
example : qstar 1 4 (cl 4 17) = 0 ∧ (topCohomologyIso 0 4).hom (qstar 0 4 (cl 4 17)) = 17 := by
  refine ⟨?_, (actual_residue 0 4 17).trans (by decide)⟩
  apply (topCohomologyIso 1 4).addCommGroupIsoToAddEquiv.injective; subsingleton

-- The failure is at the level of maps: these two maps agree on graded homology, but the
-- actual Hom-cochain pullbacks do not agree and a chain homotopy cannot exist.
example : (gradedHomologyFunctor AddCommGrpCat down).map (projection 7 8) =
    (gradedHomologyFunctor AddCommGrpCat down).map (0 : complex 7 8 ⟶ S 8) ∧
    qstar 7 8 ≠ 0 ∧ ¬ Nonempty (Homotopy (projection 7 8) 0) := by
  refine ⟨?_, ?_, (projection_not_nullhomotopic 7 8 (by decide)).2⟩
  · funext i; exact (homologyMap_projection 7 8 (by decide) i).trans (homologyMap_zero ..).symm
  · intro h
    have r := actual_residue 7 8 (-3)
    rw [h] at r
    exact (by decide : (0 : ZMod 7) ≠ -3) (by simpa using r)

private abbrev H := finiteFreeTerms.ι ⋙ gradedHomologyFunctor AddCommGrpCat down
private abbrev coval (n : ℕ) := (GradedObject.eval (C := AddCommGrpCat.{0}) (n + 1)).op ⋙
  preadditiveYoneda.obj Z

-- Specialize the arbitrary functor to Hom(H_d,ℤ), the actual right UCT term. A section
-- would be monic, but even the nonzero identity functional on a single cell is killed.
example (n : ℕ) (s : H.op ⋙ coval n ⟶ finiteFreeTerms.ι.op ⋙ homCochainComplexFunctor
    AddCommGrpCat Z ⋙ homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) (n + 1)) :
    ¬ Mono (s.app (op (singleFree n))) := by
  intro hm
  have hs := comparison_zero_on_single n (coval n) s
  let A := ((singleFree n).obj).homology (n + 1)
  let e : A ≅ Z := eqToIso (congrArg (fun K : ChainComplex AddCommGrpCat.{0} ℕ =>
    K.homology (n + 1)) (singleFree_obj n)) ≪≫ singleObjHomologySelfIso down (n + 1) Z
  have inj := (AddCommGrpCat.mono_iff_injective _).mp hm
  have he : e.hom = (0 : A ⟶ Z) := inj (show s.app (op (singleFree n)) e.hom =
    s.app (op (singleFree n)) (0 : A ⟶ Z) by rw [hs]; rfl)
  have h := e.inv_hom_id
  rw [he, comp_zero] at h
  exact (by decide : (0 : ℤ) ≠ 1) (ConcreteCategory.congr_hom h (1 : ℤ))

end MooreProjectionTest
