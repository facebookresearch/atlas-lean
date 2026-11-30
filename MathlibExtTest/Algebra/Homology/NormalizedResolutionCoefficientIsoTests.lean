/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.AdjunctionNormalizedResolution
public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedResolutionChangeFunctor
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Module.ULift
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.NormNum

/-!
# Lifted coefficient maps and an actual detector isomorphism

The lifted F₃[X]-residue module remains nonprojective and its residue augmentation is
nonsplit. The actual normalized bar functor sends inclusion, projection, diagonal and
negative coefficient maps to chain maps with the computed augmentation values. An actual
natural negative isomorphism of the restriction functor gives value2 on the transported
normalized diagram, while its extra-degeneracy conjugation retains the unit section.
The original-C comparison keeps its canonical augmentation. All coefficient carriers have
universe1, independent of the ground and polynomial rings in universe0.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open CategoryTheory.SimplicialObject.Augmented
open scoped Simplicial

namespace NormalizedResolutionCoefficientIsoTests

private abbrev k := ZMod 3
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev R := Polynomial k
private abbrev evaluation : R →+* k := Polynomial.evalRingHom 0
private instance : Module R k := Module.compHom k evaluation
private instance : Module R (k × k) := Module.compHom _ evaluation
private abbrev C := ModuleCat.{1} R
private abbrev D := ModuleCat.{1} k
private abbrev M : C := ModuleCat.of R (ULift.{1} k)
private abbrev N : C := ModuleCat.of R (ULift.{1} (k × k))
private abbrev Z : C := ModuleCat.of R (ULift.{1} R)
private def m : M := ULift.up 1
private def n : N := ULift.up (1, 1)
private abbrev F : C ⥤ D := ModuleCat.restrictScalars (Polynomial.C : k →+* R)
private abbrev E : D ⥤ C := ModuleCat.extendScalars (Polynomial.C : k →+* R)
private abbrev adj : E ⊣ F := ModuleCat.extendRestrictScalarsAdj (Polynomial.C : k →+* R)
private abbrev G := adj.toComonad
private abbrev P (X : C) := Comonad.resolutionAugmented G X

private def residue : Z ⟶ M := ModuleCat.ofHom {
  toFun := fun a => ULift.up (evaluation a.down)
  map_add' := fun a b => by apply ULift.ext; exact evaluation.map_add a.down b.down
  map_smul' := fun r a => by apply ULift.ext; exact evaluation.map_mul r a.down }
private theorem residue_epi : Epi residue := (ModuleCat.epi_iff_surjective residue).2 (by
  intro a
  refine ⟨ULift.up (Polynomial.C a.down), ?_⟩
  apply ULift.ext
  exact Polynomial.eval_C a.down)
private theorem x_torsion : (Polynomial.X : R) • m = 0 := by
  apply ULift.ext
  change evaluation Polynomial.X * (1 : k) = 0
  simp [evaluation]
private theorem nonsplit : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := by
  rintro ⟨s, hs⟩
  have h := s.hom.map_smul (Polynomial.X : R) m
  rw [x_torsion, map_zero] at h
  have hz : (Polynomial.X : R) * (s.hom m).down = 0 := congrArg ULift.down h.symm
  have hsm : (s.hom m).down = 0 := (mul_eq_zero.1 hz).resolve_left Polynomial.X_ne_zero
  have hv := ConcreteCategory.congr_hom hs m
  have hd := congrArg ULift.down hv
  change evaluation (s.hom m).down = (1 : k) at hd
  rw [hsm, map_zero] at hd
  exact zero_ne_one hd
private theorem not_projective : ¬ Projective M := by
  intro h
  let _ : Projective M := h
  let _ : Epi residue := residue_epi
  exact nonsplit ⟨Projective.factorThru (𝟙 M) residue,
    Projective.factorThru_comp (𝟙 M) residue⟩

private instance : F.PreservesEpimorphisms where
  preserves f := (ModuleCat.epi_iff_surjective (F.map f)).2
    ((ModuleCat.epi_iff_surjective f).1 inferInstance)
private theorem restriction_exact (S : ShortComplex C) (hS : S.Exact) : (S.map F).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact hS
private instance : PreservesFiniteColimits F :=
  (((CategoryTheory.Functor.exact_tfae F).out 2 4).mp restriction_exact).2
private theorem raw_projective (X : C) (r : ℕ) : Projective ((P X).left.obj (op ⦋r⦌)) := by
  let V := F.obj ((Comonad.comonadPow G r).obj X)
  have hV : Projective V := ModuleCat.projective_of_free (Module.Free.chooseBasis k V)
  rw [Comonad.resolutionAugmented_left, Comonad.resolutionBar_obj,
    Comonad.comonadPow_succ_obj_eq]
  exact adj.map_projective V hV

private abbrev B := adj.normalizedResolutionFunctor
private abbrev aug := adj.normalizedResolutionAugmentation
private def rawPoint (X : C) (a : X) : (P X).left.obj (op ⦋0⦌) :=
  (adj.unit.app (F.obj X)).hom a
private def point (X : C) (a : X) : (B.obj X).X 0 :=
  ((DoldKan.PInftyToNormalizedMooreComplex (P X).left).f 0).hom (rawPoint X a)
private theorem point_inclusion (X : C) (a : X) :
    ((inclusionOfMooreComplexMap (P X).left).f 0).hom (point X a) = rawPoint X a := by
  let K := (alternatingFaceMapComplex C).obj (P X).left
  have h := congrArg (fun f : K ⟶ K => f.f 0)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap (P X).left)
  rw [HomologicalComplex.comp_f, DoldKan.PInfty_f_0] at h
  exact ModuleCat.congr_hom h (rawPoint X a)
private theorem point_value (X : C) (a : X) : ((aug.app X).f 0).hom (point X a) = a := by
  change (adj.resolutionPointIso X).hom.hom
    (((P X).hom.app (op ⦋0⦌)).hom
      (((inclusionOfMooreComplexMap (P X).left).f 0).hom (point X a))) = a
  rw [point_inclusion]
  have h := ConcreteCategory.congr_hom (adj.right_triangle_components X) a
  change ((P X).hom.app (op ⦋0⦌)).hom (rawPoint X a) = a at h
  exact h
private theorem map_value {X Y : C} (f : X ⟶ Y) (a : X) :
    ((aug.app Y).f 0).hom (((B.map f).f 0).hom (point X a)) = f.hom a := by
  have h := adj.normalizedResolutionAugmentation_naturality_zero f
  have hv := ModuleCat.congr_hom h (point X a)
  change ((aug.app Y).f 0).hom (((B.map f).f 0).hom (point X a)) =
    f.hom (((aug.app X).f 0).hom (point X a)) at hv
  rw [point_value] at hv
  exact hv

private def inclusion : M ⟶ N := ModuleCat.ofHom {
  toFun := fun a => ULift.up (a.down, 0)
  map_add' := fun a b => by apply ULift.ext; simp
  map_smul' := fun r a => by apply ULift.ext; simp }
private def projection : N ⟶ M := ModuleCat.ofHom {
  toFun := fun a => ULift.up a.down.1
  map_add' := fun a b => by apply ULift.ext; rfl
  map_smul' := fun r a => by apply ULift.ext; rfl }
private def diagonal : N ⟶ N := ModuleCat.ofHom {
  toFun := fun a => ULift.up (2 * a.down.1, a.down.2)
  map_add' := fun a b => by apply ULift.ext; simp [mul_add]
  map_smul' := fun r a => by
    apply ULift.ext
    change (2 * (evaluation r * a.down.1), evaluation r * a.down.2) =
      (evaluation r * (2 * a.down.1), evaluation r * a.down.2)
    simp only [mul_left_comm] }
private abbrev scalarIso : M ≅ M := (LinearEquiv.neg R M).toModuleIso
private def detectorIso : F ≅ F := NatIso.ofComponents
  (fun X => (LinearEquiv.neg k (F.obj X)).toModuleIso) (by
    intro X Y f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change -((F.map f).hom a) = (F.map f).hom (-a)
    exact (map_neg (F.map f).hom a).symm)

private abbrev PM := P M
private abbrev XM := adj.mappedResolutionBar M
private abbrev ed := adj.resolutionExtraDegeneracy M
private abbrev transported := transportedExtraDegeneracy detectorIso PM ed
private def mappedPoint : ((normalizedMooreComplex D).obj XM.left).X 0 :=
  ((DoldKan.PInftyToNormalizedMooreComplex XM.left).f 0).hom (rawPoint M m)
private theorem mapped_point_value :
    ((NormalizedAugmentation.augmentation XM).f 0).hom mappedPoint = m := by
  have h := congrArg (fun f : (alternatingFaceMapComplex D).obj XM.left ⟶
      (alternatingFaceMapComplex D).obj XM.left => f.f 0)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap XM.left)
  rw [HomologicalComplex.comp_f, DoldKan.PInfty_f_0] at h
  have hv := ModuleCat.congr_hom h (rawPoint M m)
  change (XM.hom.app (op ⦋0⦌)).hom
    (((inclusionOfMooreComplexMap XM.left).f 0).hom mappedPoint) = m
  rw [hv]
  exact ConcreteCategory.congr_hom (adj.right_triangle_components M) m
private abbrev mappedIso := mappedNormalizedIso detectorIso PM
private theorem mapped_iso_value :
    (((NormalizedAugmentation.augmentation XM).f 0).hom
      ((mappedIso.hom.f 0).hom mappedPoint)).down = 2 := by
  have h := congrArg (fun f : (normalizedMooreComplex D).obj XM.left ⟶
      (ChainComplex.single₀ D).obj XM.right => f.f 0)
    (mappedNormalizedIso_augmentation detectorIso PM)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] at h
  have hv := ModuleCat.congr_hom h mappedPoint
  change ((NormalizedAugmentation.augmentation XM).f 0).hom
      ((mappedIso.hom.f 0).hom mappedPoint) =
    (detectorIso.hom.app M).hom (((NormalizedAugmentation.augmentation XM).f 0).hom mappedPoint)
    at hv
  rw [mapped_point_value] at hv
  have hd := congrArg ULift.down hv
  change (((NormalizedAugmentation.augmentation XM).f 0).hom
    ((mappedIso.hom.f 0).hom mappedPoint)).down = -(1 : k) at hd
  exact hd.trans (by norm_num)

private theorem transported_section : transported.s'.hom m = rawPoint M m := by
  rw [transportedExtraDegeneracy_s']
  change -((adj.unit.app (F.obj M)).hom (-m)) = rawPoint M m
  rw [map_neg, neg_neg]
  rfl

example : ¬ Projective M := not_projective
example : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := nonsplit
example : (((aug.app M).f 0).hom (point M m)).down = 1 := by rw [point_value]; rfl
example : point M m ≠ 0 := by
  intro h
  have hv := point_value M m
  rw [h, map_zero] at hv
  have hd := congrArg ULift.down hv
  change (0 : k) = 1 at hd
  norm_num at hd
example : (((aug.app N).f 0).hom (((B.map inclusion).f 0).hom (point M m))).down = (1, 0) := by
  rw [map_value]
  rfl
example : (((aug.app M).f 0).hom (((B.map projection).f 0).hom (point N n))).down = 1 := by
  rw [map_value]
  rfl
example : (((aug.app N).f 0).hom (((B.map diagonal).f 0).hom (point N n))).down = (2, 1) := by
  rw [map_value]
  change ((2 : k) * 1, (1 : k)) = (2, 1)
  rw [mul_one]
example : (((aug.app M).f 0).hom
    (((B.mapIso scalarIso).hom.f 0).hom (point M m))).down = 2 := by
  change (((aug.app M).f 0).hom (((B.map scalarIso.hom).f 0).hom (point M m))).down = 2
  rw [map_value]
  change -(1 : k) = 2
  norm_num
example : transported.s'.hom m = rawPoint M m := transported_section
example : (((NormalizedAugmentation.augmentation XM).f 0).hom
    ((mappedIso.hom.f 0).hom mappedPoint)).down = 2 := mapped_iso_value
example : (mappedIso.hom.f 0).hom mappedPoint ≠ 0 := by
  intro h
  have hv := mapped_iso_value
  rw [h, map_zero] at hv
  norm_num at hv
example : (changeFunctorComplexIso detectorIso PM (raw_projective M) ed).hom ≫
    (normalizedProjectiveResolutionOfExtraDegeneracy F PM (raw_projective M) transported).π =
      (normalizedProjectiveResolutionOfExtraDegeneracy F PM (raw_projective M) ed).π :=
  changeFunctorComplexIso_comp_π detectorIso PM (raw_projective M) ed
example : HomologicalComplex.homologyMap (B.map inclusion) 0 =
    HomologicalComplex.homologyMap (ProjectiveResolution.lift inclusion
      (adj.normalizedResolution M (raw_projective M))
      (adj.normalizedResolution N (raw_projective N))) 0 :=
  adj.normalizedResolution_homologyMap_eq_lift inclusion (raw_projective M) (raw_projective N) 0

end NormalizedResolutionCoefficientIsoTests

end
