/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.AdjunctionExtraDegeneracy
public import MathlibExt.AlgebraicTopology.SimplicialObject.NormalizedResolutionComparison
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.NormNum

/-!
# Nonidentity comparison maps on a nonsplit polynomial residue module

The F₃[X]-module F₃ through evaluation at zero is not projective. Restriction to F₃
earns raw bar projectivity and the adjunction's left extra degeneracy. The scalar2
point map induces its actual normalized bar map, whose independently projected unit
has augmentation2≠0. The native projective lift has the same computed augmentation
and the same homology map, through the general comparison homotopy. No comparison
square or quasi-isomorphism is supplied as an input.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open CategoryTheory.SimplicialObject.Augmented
open scoped Simplicial

namespace NormalizedPolynomialResolutionNaturalityTests

private abbrev k := ZMod 3
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev R := Polynomial k
private abbrev evaluation : R →+* k := Polynomial.evalRingHom 0
private instance : Module R k := Module.compHom k evaluation
private abbrev C := ModuleCat.{0} R
private abbrev D := ModuleCat.{0} k
private abbrev M : C := ModuleCat.of R k
private abbrev Z : C := ModuleCat.of R R
private abbrev F : C ⥤ D := ModuleCat.restrictScalars (Polynomial.C : k →+* R)
private abbrev E : D ⥤ C := ModuleCat.extendScalars (Polynomial.C : k →+* R)
private abbrev adj : E ⊣ F := ModuleCat.extendRestrictScalarsAdj (Polynomial.C : k →+* R)
private abbrev G := adj.toComonad
private abbrev P := Comonad.resolutionAugmented G M

private def residue : Z ⟶ M := ModuleCat.ofHom {
  toFun := evaluation
  map_add' := evaluation.map_add
  map_smul' := evaluation.map_mul }
private theorem residue_epi : Epi residue := (ModuleCat.epi_iff_surjective residue).2 (by
  intro a
  exact ⟨Polynomial.C a, Polynomial.eval_C a⟩)
private theorem x_torsion : (Polynomial.X : R) • (1 : M) = 0 := by
  change evaluation Polynomial.X * (1 : k) = 0
  simp [evaluation]
private theorem nonsplit : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := by
  rintro ⟨s, hs⟩
  have h := s.hom.map_smul (Polynomial.X : R) (1 : M)
  rw [x_torsion, map_zero] at h
  have hzero : (Polynomial.X : R) * s.hom (1 : M) = 0 := h.symm
  have hsone : s.hom (1 : M) = 0 :=
    (mul_eq_zero.1 hzero).resolve_left Polynomial.X_ne_zero
  have hv := ConcreteCategory.congr_hom hs (1 : M)
  change evaluation (s.hom (1 : M)) = (1 : k) at hv
  rw [hsone, map_zero] at hv
  exact zero_ne_one hv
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
private theorem raw_projective (n : ℕ) : Projective (P.left.obj (op ⦋n⦌)) := by
  let V := F.obj ((Comonad.comonadPow G n).obj M)
  have hV : Projective V := ModuleCat.projective_of_free (Module.Free.chooseBasis k V)
  rw [Comonad.resolutionAugmented_left, Comonad.resolutionBar_obj,
    Comonad.comonadPow_succ_obj_eq]
  exact adj.map_projective V hV
private abbrev ed := adj.resolutionExtraDegeneracy M
private abbrev resolution :=
  normalizedProjectiveResolutionOfExtraDegeneracy F P raw_projective ed

private def rawUnit : P.left.obj (op ⦋0⦌) := (adj.unit.app (F.obj M)).hom (1 : F.obj M)
private def unit : resolution.complex.X 0 :=
  ((DoldKan.PInftyToNormalizedMooreComplex P.left).f 0).hom rawUnit
private theorem raw_unit : (P.hom.app (op ⦋0⦌)).hom rawUnit = 1 := by
  have h := ConcreteCategory.congr_hom (adj.right_triangle_components M) (1 : F.obj M)
  change (P.hom.app (op ⦋0⦌)).hom rawUnit = (1 : M) at h
  exact h
private theorem included_unit : ((inclusionOfMooreComplexMap P.left).f 0).hom unit = rawUnit := by
  let A := (alternatingFaceMapComplex C).obj P.left
  have h := congrArg (fun f : A ⟶ A => f.f 0)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap P.left)
  rw [HomologicalComplex.comp_f, DoldKan.PInfty_f_0] at h
  exact ModuleCat.congr_hom h rawUnit
private theorem augmentation_unit : (resolution.π.f 0).hom unit = 1 := by
  rw [normalizedProjectiveResolutionOfExtraDegeneracy_π, NormalizedAugmentation.augmentation,
    HomologicalComplex.comp_f]
  change (P.hom.app (op ⦋0⦌)).hom
    (((inclusionOfMooreComplexMap P.left).f 0).hom unit) = 1
  rw [included_unit]
  exact raw_unit

private def twice : M ⟶ M := ModuleCat.ofHom ((2 : R) • (LinearMap.id : M →ₗ[R] M))
private theorem twice_unit : twice.hom (1 : M) = (2 : M) := by
  change evaluation (2 : R) * (1 : k) = 2
  rw [map_ofNat, mul_one]
private theorem twice_involution : twice ≫ twice = 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change evaluation (2 : R) * (evaluation (2 : R) * a) = a
  have h : evaluation (2 : R) = (2 : k) := by simp only [map_ofNat]
  rw [h, ← mul_assoc]
  have h₂ : (2 : k) * 2 = 1 := by norm_num
  rw [h₂, one_mul]
private abbrev barTwice := Comonad.resolutionHom G twice
private def normalizedTwice : resolution.complex ⟶ resolution.complex :=
  (normalizedMooreComplex C).map barTwice.left
private theorem normalized_square : normalizedTwice ≫ resolution.π =
    resolution.π ≫ (ChainComplex.single₀ C).map twice := by
  exact normalizedProjectiveResolutionOfExtraDegeneracy_map_comp_π
    F barTwice raw_projective raw_projective ed ed

private theorem normalized_value :
    (resolution.π.f 0).hom ((normalizedTwice.f 0).hom unit) = (2 : M) := by
  have h := congrArg (fun f : resolution.complex ⟶ (ChainComplex.single₀ C).obj P.right => f.f 0)
    normalized_square
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] at h
  have hv := ModuleCat.congr_hom h unit
  change (resolution.π.f 0).hom ((normalizedTwice.f 0).hom unit) =
    twice.hom ((resolution.π.f 0).hom unit) at hv
  rw [augmentation_unit] at hv
  exact hv.trans twice_unit
private theorem native_lift_value :
    (resolution.π.f 0).hom
        (((ProjectiveResolution.lift twice resolution resolution).f 0).hom unit) = (2 : M) := by
  have h := ProjectiveResolution.lift_commutes_zero twice resolution resolution
  have hv := ModuleCat.congr_hom h unit
  change (resolution.π.f 0).hom
      (((ProjectiveResolution.lift twice resolution resolution).f 0).hom unit) =
    twice.hom ((resolution.π.f 0).hom unit) at hv
  rw [augmentation_unit] at hv
  exact hv.trans twice_unit

private def comparisonHomotopy :
    _root_.Homotopy normalizedTwice (ProjectiveResolution.lift twice resolution resolution) :=
  normalizedProjectiveResolutionOfExtraDegeneracyLiftHomotopy
    F barTwice raw_projective raw_projective ed ed
private theorem normalized_involution : normalizedTwice ≫ normalizedTwice = 𝟙 _ := by
  have hBar : barTwice ≫ barTwice = 𝟙 P :=
    (Comonad.resolutionHom_comp G twice twice).trans
      ((congrArg (fun f : M ⟶ M => Comonad.resolutionHom G f) twice_involution).trans
        (Comonad.resolutionHom_id G M))
  have hLeft : barTwice.left ≫ barTwice.left = 𝟙 P.left :=
    congrArg (fun f : P ⟶ P => f.left) hBar
  exact ((normalizedMooreComplex C).map_comp barTwice.left barTwice.left).symm.trans
    ((congrArg (normalizedMooreComplex C).map hLeft).trans
      ((normalizedMooreComplex C).map_id P.left))

example : ¬ Projective M := not_projective
example : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := nonsplit
example : (resolution.π.f 0).hom unit = 1 ∧ unit ≠ 0 := by
  refine ⟨augmentation_unit, ?_⟩
  intro h
  have hv := augmentation_unit
  rw [h, map_zero] at hv
  exact zero_ne_one hv
example : (resolution.complex.d 0 0).hom unit = 0 := by
  rw [resolution.complex.shape 0 0 (by decide)]
  rfl
example : twice.hom (1 : M) = 2 ∧ twice ≠ 𝟙 M := by
  refine ⟨twice_unit, ?_⟩
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : M)
  change twice.hom (1 : M) = 1 at hv
  rw [twice_unit] at hv
  norm_num at hv
example : normalizedTwice ≫ resolution.π =
    resolution.π ≫ (ChainComplex.single₀ C).map twice := normalized_square
example : (resolution.π.f 0).hom ((normalizedTwice.f 0).hom unit) = 2 := normalized_value
example : (normalizedTwice.f 0).hom unit ≠ 0 := by
  intro h
  have hv := normalized_value
  rw [h, map_zero] at hv
  norm_num at hv
example : (resolution.π.f 0).hom
    (((ProjectiveResolution.lift twice resolution resolution).f 0).hom unit) = 2 :=
  native_lift_value
example : HomologicalComplex.homologyMap normalizedTwice 0 =
    HomologicalComplex.homologyMap (ProjectiveResolution.lift twice resolution resolution) 0 :=
  comparisonHomotopy.homologyMap_eq 0
example : normalizedTwice ≫ normalizedTwice = 𝟙 _ := normalized_involution

end NormalizedPolynomialResolutionNaturalityTests

end
