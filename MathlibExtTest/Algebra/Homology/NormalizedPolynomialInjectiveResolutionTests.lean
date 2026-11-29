/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Abelian.Injective.OpDuality
public import MathlibExt.AlgebraicTopology.CosimplicialObject.NormalizedInjectiveResolution
public import MathlibExt.AlgebraicTopology.CosimplicialObject.ExtraCodegeneracyOpposite
public import MathlibExt.AlgebraicTopology.CosimplicialObject.NormalizationKernel
public import MathlibExt.CategoryTheory.Comonad.AdjunctionExtraDegeneracyNaturality
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public meta import Mathlib.Tactic.NormNum

/-!
# A noninjective opposite residue module in normalized resolution data

The ring is `F₃[X]`, and the residue module is `F₃` with the action obtained by evaluation
at zero. The actual evaluation map is epic and nonsplit: `X` annihilates the residue unit,
whereas the polynomial ring has no nonzero `X`-torsion. Its opposite is therefore a
nonsplit monomorphism, and the opposite residue object is noninjective. These facts are
earned from the literal module data before any normalized resolution comparison.
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology
open CategoryTheory.Comonad
open scoped Simplicial TensorProduct

namespace MathlibExtTest.NormalizedPolynomialInjectiveResolution

private abbrev k := ZMod 3
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev R := Polynomial k
private abbrev evaluation : R →+* k := Polynomial.evalRingHom 0
private instance : Module R k := Module.compHom k evaluation
private abbrev C₀ := ModuleCat.{0} R
private abbrev D₀ := ModuleCat.{0} k
private abbrev C := C₀ᵒᵖ
private abbrev D := D₀ᵒᵖ
private abbrev M : C₀ := ModuleCat.of R k
private abbrev Z : C₀ := ModuleCat.of R R

private def residue : Z ⟶ M := ModuleCat.ofHom
  { toFun := evaluation
    map_add' := evaluation.map_add
    map_smul' := evaluation.map_mul }

private lemma residue_epi : Epi residue := (ModuleCat.epi_iff_surjective residue).2 (by
  intro a
  refine ⟨Polynomial.C a, ?_⟩
  exact Polynomial.eval_C a)

private lemma x_torsion : (Polynomial.X : R) • (1 : k) = 0 := by
  change Polynomial.eval (0 : k) Polynomial.X * (1 : k) = 0
  rw [Polynomial.eval_X, zero_mul]

private lemma residue_nonsplit : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := by
  rintro ⟨s, hs⟩
  have h := s.hom.map_smul (Polynomial.X : R) (1 : k)
  rw [x_torsion, map_zero] at h
  have hzero : (Polynomial.X : R) * s.hom (1 : k) = 0 := h.symm
  have hsone : s.hom (1 : k) = 0 :=
    (mul_eq_zero.1 hzero).resolve_left Polynomial.X_ne_zero
  have hv := ConcreteCategory.congr_hom hs (1 : k)
  change evaluation (s.hom (1 : k)) = (1 : k) at hv
  rw [hsone, map_zero] at hv
  exact zero_ne_one hv

private lemma target_not_projective : ¬ Projective M := by
  intro h
  let _ : Projective M := h
  let _ : Epi residue := residue_epi
  exact residue_nonsplit ⟨Projective.factorThru (𝟙 M) residue,
    Projective.factorThru_comp (𝟙 M) residue⟩

private abbrev oppositeResidue : op M ⟶ op Z := residue.op

private lemma opposite_residue_mono : Mono oppositeResidue := by
  let _ : Epi residue := residue_epi
  infer_instance

private lemma opposite_residue_nonsplit :
    ¬ ∃ r : op Z ⟶ op M, oppositeResidue ≫ r = 𝟙 (op M) := by
  rintro ⟨r, hr⟩
  apply residue_nonsplit
  refine ⟨r.unop, ?_⟩
  have h := congrArg (fun g : op M ⟶ op M => g.unop) hr
  simpa only [oppositeResidue, unop_comp, unop_id, Quiver.Hom.unop_op] using h

private lemma target_not_injective : ¬ Injective (op M) := by
  intro h
  let _ : Injective (op M) := h
  have hP : Projective M := by infer_instance
  exact target_not_projective hP

private def scalar (a : k) : M ⟶ M := ModuleCat.ofHom
  { toFun := fun x => a * x
    map_add' := mul_add a
    map_smul' := by
      intro r x
      change a * (evaluation r * x) = evaluation r * (a * x)
      exact mul_left_comm a (evaluation r) x }

example : ¬ ∃ s : M ⟶ Z, s ≫ residue = 𝟙 M := residue_nonsplit
example : Mono oppositeResidue := opposite_residue_mono
example : ¬ ∃ r : op Z ⟶ op M, oppositeResidue ≫ r = 𝟙 (op M) :=
  opposite_residue_nonsplit
example : ¬ Injective (op M) := target_not_injective
example : (scalar (2 : k)).op.unop.hom (1 : k) = (2 : k) := mul_one 2

private abbrev U : C₀ ⥤ D₀ := ModuleCat.restrictScalars (Polynomial.C : k →+* R)
private abbrev E : D₀ ⥤ C₀ := ModuleCat.extendScalars (Polynomial.C : k →+* R)
private abbrev adj : E ⊣ U := ModuleCat.extendRestrictScalarsAdj (Polynomial.C : k →+* R)
private abbrev G := adj.toComonad
private abbrev P := resolutionAugmented G M
private abbrev Q := P.rightOp
private abbrev F : C ⥤ D := U.op

private lemma restriction_exact (S : ShortComplex C₀) (hS : S.Exact) : (S.map U).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact hS

private instance : U.PreservesHomology :=
  ((CategoryTheory.Functor.exact_tfae U).out 3 2).mpr restriction_exact

private instance : U.PreservesEpimorphisms where
  preserves g := (ModuleCat.epi_iff_surjective (U.map g)).2
    ((ModuleCat.epi_iff_surjective g).1 inferInstance)

private instance : U.ReflectsIsomorphisms where
  reflects g _ := by
    let _ : IsIso ((forget C₀).map g) := by
      change IsIso ((forget D₀).map (U.map g))
      infer_instance
    exact isIso_of_reflects_iso g (forget C₀)

private instance : F.PreservesHomology := by
  let _ : PreservesFiniteLimits U := U.preservesFiniteLimits_of_preservesHomology
  let _ : PreservesFiniteColimits U := U.preservesFiniteColimits_of_preservesHomology
  let _ : PreservesFiniteLimits F := preservesFiniteLimits_op U
  let _ : PreservesFiniteColimits F := preservesFiniteColimits_op U
  exact ((CategoryTheory.Functor.exact_tfae F).out 3 4).mpr ⟨inferInstance, inferInstance⟩

private instance : F.ReflectsIsomorphisms where
  reflects g _ := by
    let _ : IsIso (U.map g.unop) := by
      change IsIso ((F.map g).unop)
      infer_instance
    let _ : IsIso g.unop := isIso_of_reflects_iso g.unop U
    exact (isIso_unop_iff g).mp inferInstance

private lemma raw_projective (n : ℕ) : Projective (P.left.obj (op ⦋n⦌)) := by
  let V := U.obj ((comonadPow G n).obj M)
  have hV : Projective V := ModuleCat.projective_of_free (Basis.ofVectorSpace k V)
  rw [resolutionAugmented_left, resolutionBar_obj, comonadPow_succ_obj_eq]
  exact adj.map_projective V hV

private lemma raw_injective (n : ℕ) : Injective (Q.right.obj ⦋n⦌) := by
  change Injective (op (P.left.obj (op ⦋n⦌)))
  let _ : Projective (P.left.obj (op ⦋n⦌)) := raw_projective n
  infer_instance

private def extraCodegeneracy : NormalizedCoaugmentation.MappedExtraCodegeneracy F Q :=
  NormalizedCoaugmentation.rightOpExtraCodegeneracy U P (adj.resolutionExtraDegeneracy M)

private abbrev resolution :=
  CosimplicialObject.Augmented.normalizedInjectiveResolution F Q raw_injective extraCodegeneracy

private abbrev ε₀ := P.hom.app (op ⦋0⦌)
private def rawUnit : P.left.obj (op ⦋0⦌) := (adj.unit.app (U.obj M)).hom (1 : k)
private def rawTwo : P.left.obj (op ⦋0⦌) := (adj.unit.app (U.obj M)).hom (2 : k)

private lemma raw_unit_augmentation : ε₀.hom rawUnit = (1 : k) := by
  have h := ConcreteCategory.congr_hom (adj.right_triangle_components M) (1 : k)
  change ε₀.hom rawUnit = (1 : k) at h
  exact h

private lemma raw_two_augmentation : ε₀.hom rawTwo = (2 : k) := by
  have h := ConcreteCategory.congr_hom (adj.right_triangle_components M) (2 : k)
  change ε₀.hom rawTwo = (2 : k) at h
  exact h

private lemma bar_coaugmentation_nonsplit :
    ¬ ∃ r : Q.right.obj ⦋0⦌ ⟶ Q.left, Q.hom.app ⦋0⦌ ≫ r = 𝟙 Q.left := by
  rintro ⟨r, hr⟩
  let _ : Injective (Q.right.obj ⦋0⦌) := raw_injective 0
  have h : Retract Q.left (Q.right.obj ⦋0⦌) :=
    { i := Q.hom.app ⦋0⦌, r := r, retract := hr }
  exact target_not_injective h.injective

private abbrev rawCo := (alternatingCofaceMapComplex C).obj Q.right
private abbrev normCo := (normalizedCofaceMapComplex C).obj Q.right
private abbrev inclusion := (inclusionOfNormalizedCofaceMapComplex C).app Q.right
private abbrev projection := (normalizedCofaceMapProjection C).app Q.right

private def normalizedUnit : (normCo.X 0).unop := (inclusion.f 0).unop.hom rawUnit
private def normalizedTwo : (normCo.X 0).unop := (inclusion.f 0).unop.hom rawTwo

private lemma normalization_roundtrip (z : P.left.obj (op ⦋0⦌)) :
    (projection.f 0).unop.hom ((inclusion.f 0).unop.hom z) = z := by
  have h := normalizedCofaceMapProjection_f_comp_inclusion Q.right 0
  have hu := congrArg (fun g : rawCo.X 0 ⟶ rawCo.X 0 => g.unop) h
  simp only [unop_comp, DoldKan.PInfty_f_0, unop_id] at hu
  exact ConcreteCategory.congr_hom hu z

private lemma normalized_augmentation (z : P.left.obj (op ⦋0⦌)) :
    (resolution.ι.f 0).unop.hom ((inclusion.f 0).unop.hom z) = ε₀.hom z := by
  rw [CosimplicialObject.Augmented.normalizedInjectiveResolution_ι,
    NormalizedCoaugmentation.coaugmentation_f_zero]
  change ε₀.hom ((projection.f 0).unop.hom ((inclusion.f 0).unop.hom z)) = ε₀.hom z
  rw [normalization_roundtrip]

private lemma normalized_unit_value : (resolution.ι.f 0).unop.hom normalizedUnit = (1 : k) :=
  (normalized_augmentation rawUnit).trans raw_unit_augmentation

private lemma normalized_two_value : (resolution.ι.f 0).unop.hom normalizedTwo = (2 : k) :=
  (normalized_augmentation rawTwo).trans raw_two_augmentation

private abbrev barScalar := resolutionHom G (scalar (2 : k))
private abbrev coScalar := (simplicialToCosimplicialAugmented C₀).map barScalar.op
private abbrev normalizedScalar := (normalizedCofaceMapComplex C).map coScalar.right

private lemma raw_scalar_square : (scalar (2 : k)).op ≫ Q.hom.app ⦋0⦌ =
    Q.hom.app ⦋0⦌ ≫ coScalar.right.app ⦋0⦌ := by
  have h := NatTrans.congr_app coScalar.w ⦋0⦌
  change (scalar (2 : k)).op ≫ Q.hom.app ⦋0⦌ =
    Q.hom.app ⦋0⦌ ≫ coScalar.right.app ⦋0⦌ at h
  exact h

private lemma projection_scalar_square : coScalar.right.app ⦋0⦌ ≫ projection.f 0 =
    projection.f 0 ≫ normalizedScalar.f 0 := by
  have h := congrArg (fun g => g.f 0)
    ((normalizedCofaceMapProjection C).naturality coScalar.right)
  simp only [HomologicalComplex.comp_f] at h
  exact h

private lemma normalized_scalar_square : (scalar (2 : k)).op ≫ resolution.ι.f 0 =
    resolution.ι.f 0 ≫ normalizedScalar.f 0 := by
  rw [CosimplicialObject.Augmented.normalizedInjectiveResolution_ι,
    NormalizedCoaugmentation.coaugmentation_f_zero]
  calc
    _ = ((scalar (2 : k)).op ≫ Q.hom.app ⦋0⦌) ≫ projection.f 0 := by
      simp only [Category.assoc]
    _ = Q.hom.app ⦋0⦌ ≫ coScalar.right.app ⦋0⦌ ≫ projection.f 0 := by
      rw [raw_scalar_square]
      simp only [Category.assoc]
    _ = Q.hom.app ⦋0⦌ ≫ projection.f 0 ≫ normalizedScalar.f 0 := by
      rw [projection_scalar_square]
    _ = (Q.hom.app ⦋0⦌ ≫ projection.f 0) ≫ normalizedScalar.f 0 := by
      simp only [Category.assoc]

private lemma normalized_scalar_value : (resolution.ι.f 0).unop.hom
    ((normalizedScalar.f 0).unop.hom normalizedUnit) = (2 : k) := by
  have h := congrArg (fun g : Q.left ⟶ normCo.X 0 => g.unop) normalized_scalar_square
  simp only [unop_comp, Quiver.Hom.unop_op] at h
  have hp := ConcreteCategory.congr_hom h normalizedUnit
  change (scalar (2 : k)).hom ((resolution.ι.f 0).unop.hom normalizedUnit) =
    (resolution.ι.f 0).unop.hom ((normalizedScalar.f 0).unop.hom normalizedUnit) at hp
  rw [normalized_unit_value] at hp
  exact hp.symm.trans (mul_one 2)

private lemma normalized_coaugmentation_nonsplit :
    ¬ ∃ r : resolution.cocomplex.X 0 ⟶ Q.left, resolution.ι.f 0 ≫ r = 𝟙 Q.left := by
  rintro ⟨r, hr⟩
  let _ : Injective (resolution.cocomplex.X 0) := resolution.injective 0
  have h : Retract Q.left (resolution.cocomplex.X 0) :=
    { i := resolution.ι.f 0, r := r, retract := hr }
  exact target_not_injective h.injective

example (n : ℕ) : Injective (Q.right.obj ⦋n⦌) := raw_injective n

example : ¬ ∃ r : Q.right.obj ⦋0⦌ ⟶ Q.left, Q.hom.app ⦋0⦌ ≫ r = 𝟙 Q.left :=
  bar_coaugmentation_nonsplit

example : ¬ ∃ r : resolution.cocomplex.X 0 ⟶ Q.left, resolution.ι.f 0 ≫ r = 𝟙 Q.left :=
  normalized_coaugmentation_nonsplit

example : (resolution.ι.f 0).unop.hom normalizedUnit = (1 : k) := normalized_unit_value

example : normalizedUnit ≠ 0 := by
  intro h
  have hv := normalized_unit_value
  rw [h, map_zero] at hv
  exact zero_ne_one hv

example : (resolution.ι.f 0).unop.hom normalizedTwo = (2 : k) := normalized_two_value

example : (resolution.ι.f 0).unop.hom
    ((normalizedScalar.f 0).unop.hom normalizedUnit) = (2 : k) := normalized_scalar_value

example : (normalizedScalar.f 0).unop.hom normalizedUnit ≠ normalizedUnit := by
  intro h
  have hv := congrArg (resolution.ι.f 0).unop.hom h
  rw [normalized_scalar_value, normalized_unit_value] at hv
  norm_num [k] at hv

end MathlibExtTest.NormalizedPolynomialInjectiveResolution
