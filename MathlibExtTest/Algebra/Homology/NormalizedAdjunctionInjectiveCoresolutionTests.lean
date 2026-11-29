/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Monad.NormalizedInjectiveCoresolutionMaps
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# Actual adjunction inputs for a noninjective opposite residue module

The target is the opposite of the evaluation-at-zero residue module over F₃[X].
Its nonsplit monomorphism into the opposite polynomial module proves that the target
is noninjective. Restriction to the field, followed by opposite scalar extension,
is the adjunction used by the actual monad coresolution.

Every coefficient object F(T^n M) is the opposite of a field vector space. Its injectivity
is earned from a vector-space basis, before calling the normalized resolution factory.
The raw unit and coefficient-two points come from the actual scalar-extension unit.
Native right-adjoint maps and normalization are evaluated on these points; no target
injectivity, extra codegeneracy or quasi-isomorphism is supplied as an input.
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology
open CategoryTheory.Monad
open scoped Simplicial TensorProduct

namespace MathlibExtTest.NormalizedAdjunctionInjectiveCoresolution

private abbrev k := ZMod 3
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev A := Polynomial k
private abbrev evaluation : A →+* k := Polynomial.evalRingHom 0
private instance : Module A k := Module.compHom k evaluation
private abbrev C₀ := ModuleCat.{0} A
private abbrev D₀ := ModuleCat.{0} k
private abbrev C := C₀ᵒᵖ
private abbrev D := D₀ᵒᵖ
private abbrev M : C₀ := ModuleCat.of A k
private abbrev AO : C₀ := ModuleCat.of A A
private abbrev N : C := op M

private def residue : AO ⟶ M := ModuleCat.ofHom
  { toFun := evaluation
    map_add' := evaluation.map_add
    map_smul' := evaluation.map_mul }

private lemma residue_epi : Epi residue := (ModuleCat.epi_iff_surjective residue).2 (by
  intro a
  exact ⟨Polynomial.C a, Polynomial.eval_C a⟩)

private lemma residue_nonsplit : ¬ ∃ s : M ⟶ AO, s ≫ residue = 𝟙 M := by
  rintro ⟨s, hs⟩
  have h := s.hom.map_smul (Polynomial.X : A) (1 : k)
  have hx : (Polynomial.X : A) • (1 : k) = 0 := by
    change Polynomial.eval (0 : k) Polynomial.X * (1 : k) = 0
    rw [Polynomial.eval_X, zero_mul]
  rw [hx, map_zero] at h
  have hzero : (Polynomial.X : A) * s.hom (1 : k) = 0 := h.symm
  have hsone : s.hom (1 : k) = 0 :=
    (mul_eq_zero.1 hzero).resolve_left Polynomial.X_ne_zero
  have hv := ConcreteCategory.congr_hom hs (1 : k)
  change evaluation (s.hom (1 : k)) = (1 : k) at hv
  rw [hsone, map_zero] at hv
  exact zero_ne_one hv

private lemma target_noninjective : ¬ Injective N := by
  intro h
  let _ : Injective N := h
  let _ : Projective M := by infer_instance
  let _ : Epi residue := residue_epi
  exact residue_nonsplit ⟨Projective.factorThru (𝟙 M) residue,
    Projective.factorThru_comp (𝟙 M) residue⟩

private def scalar (a : k) : M ⟶ M := ModuleCat.ofHom
  { toFun := fun x => a * x
    map_add' := mul_add a
    map_smul' := by
      intro r x
      change a * (evaluation r * x) = evaluation r * (a * x)
      exact mul_left_comm a (evaluation r) x }

private abbrev U : C₀ ⥤ D₀ := ModuleCat.restrictScalars (Polynomial.C : k →+* A)
private abbrev E : D₀ ⥤ C₀ := ModuleCat.extendScalars (Polynomial.C : k →+* A)
private abbrev baseAdj : E ⊣ U :=
  ModuleCat.extendRestrictScalarsAdj (Polynomial.C : k →+* A)
private abbrev F : C ⥤ D := U.op
private abbrev right : D ⥤ C := E.op
private abbrev adj : F ⊣ right := baseAdj.op
private abbrev T := adj.toMonad
private abbrev P := coresolutionAugmented T N

private lemma restriction_exact (S : ShortComplex C₀) (hS : S.Exact) : (S.map U).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  exact hS

private instance : U.PreservesHomology :=
  ((CategoryTheory.Functor.exact_tfae U).out 3 2).mpr restriction_exact

private instance : U.ReflectsIsomorphisms where
  reflects g _ := by
    let _ : IsIso ((forget C₀).map g) := by
      change IsIso ((forget D₀).map (U.map g))
      infer_instance
    exact isIso_of_reflects_iso g (forget C₀)

private instance : F.Additive := by infer_instance
private instance : F.PreservesHomology := by infer_instance
private instance : F.ReflectsIsomorphisms := by infer_instance

private lemma coefficient_injective (n : ℕ) :
    Injective (F.obj ((monadPow T n).obj N)) := by
  let V : D₀ := (F.obj ((monadPow T n).obj N)).unop
  let _ : Projective V := ModuleCat.projective_of_free (Basis.ofVectorSpace k V)
  change Injective (op V)
  infer_instance

private lemma raw_injective (n : ℕ) : Injective (P.right.obj ⦋n⦌) := by
  let _ : PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
  let _ : F.PreservesMonomorphisms := inferInstance
  exact adjunctionCoresolution_raw_injective adj N coefficient_injective n

private abbrev resolution :=
  adjunctionNormalizedInjectiveResolution adj N coefficient_injective
private abbrev pointIso := coresolutionPointIso adj N
private abbrev degreeChart := coresolutionObjIso T N 0

private lemma point_inv : pointIso.inv = 𝟙 N := by
  unfold pointIso coresolutionPointIso
  rfl

private lemma degree_chart_hom : degreeChart.hom = 𝟙 (T.obj N) := by
  rw [coresolutionObjIso_hom]
  rfl

private abbrev rawCoaugmentation : N ⟶ P.right.obj ⦋0⦌ :=
  pointIso.inv ≫ P.hom.app ⦋0⦌
private abbrev rawDecode : (P.right.obj ⦋0⦌).unop ⟶ M := rawCoaugmentation.unop

private def rawUnit : (P.right.obj ⦋0⦌).unop :=
  degreeChart.hom.unop.hom ((baseAdj.unit.app (U.obj M)).hom (1 : k))
private def rawTwo : (P.right.obj ⦋0⦌).unop :=
  degreeChart.hom.unop.hom ((baseAdj.unit.app (U.obj M)).hom (2 : k))

private lemma raw_unit_value : rawDecode.hom rawUnit = (1 : k) := by
  have h := ConcreteCategory.congr_hom (baseAdj.right_triangle_components M) (1 : k)
  unfold rawDecode rawCoaugmentation
  rw [point_inv, Category.id_comp, coresolutionAugmented_hom_zero]
  unfold rawUnit
  rw [degree_chart_hom]
  change (baseAdj.counit.app M).hom ((baseAdj.unit.app (U.obj M)).hom (1 : k)) = 1
  exact h

private lemma raw_two_value : rawDecode.hom rawTwo = (2 : k) := by
  have h := ConcreteCategory.congr_hom (baseAdj.right_triangle_components M) (2 : k)
  unfold rawDecode rawCoaugmentation
  rw [point_inv, Category.id_comp, coresolutionAugmented_hom_zero]
  unfold rawTwo
  rw [degree_chart_hom]
  change (baseAdj.counit.app M).hom ((baseAdj.unit.app (U.obj M)).hom (2 : k)) = 2
  exact h

private abbrev sourceScalar : N ⟶ N := (scalar (2 : k)).op
private abbrev rawScalar : P.right.obj ⦋0⦌ ⟶ P.right.obj ⦋0⦌ :=
  ((coresolutionFunctor T).map sourceScalar).app ⦋0⦌
private abbrev rightScalar : P.right.obj ⦋0⦌ ⟶ P.right.obj ⦋0⦌ :=
  right.map (F.map sourceScalar)

private lemma raw_scalar_eq_right : rawScalar = rightScalar := by
  have h := coresolutionObjIso_naturality T sourceScalar 0
  simpa only [degree_chart_hom, Category.id_comp, Category.comp_id] using h

private lemma right_scalar_unit : rightScalar.unop.hom rawUnit = rawTwo := by
  unfold rawUnit rawTwo
  rw [degree_chart_hom]
  have h := ConcreteCategory.congr_hom (baseAdj.unit.naturality (U.map (scalar (2 : k))))
    (1 : k)
  change (baseAdj.unit.app (U.obj M)).hom ((scalar (2 : k)).hom (1 : k)) =
    rightScalar.unop.hom ((baseAdj.unit.app (U.obj M)).hom (1 : k)) at h
  have hs : (scalar (2 : k)).hom (1 : k) = (2 : k) := mul_one 2
  rw [hs] at h
  exact h.symm

private lemma raw_coaugmentation_nonsplit :
    ¬ ∃ r : P.right.obj ⦋0⦌ ⟶ N, rawCoaugmentation ≫ r = 𝟙 N := by
  rintro ⟨r, hr⟩
  let _ : Injective (P.right.obj ⦋0⦌) := raw_injective 0
  have h : Retract N (P.right.obj ⦋0⦌) := { i := rawCoaugmentation, r := r, retract := hr }
  exact target_noninjective h.injective

private abbrev rawCo := (alternatingCofaceMapComplex C).obj P.right
private abbrev normCo := (normalizedCoresolutionFunctor adj).obj N
private abbrev inclusion := (inclusionOfNormalizedCofaceMapComplex C).app P.right
private abbrev projection := (normalizedCofaceMapProjection C).app P.right

private def normalizedUnit : (normCo.X 0).unop := (inclusion.f 0).unop.hom rawUnit
private def normalizedTwo : (normCo.X 0).unop := (inclusion.f 0).unop.hom rawTwo

private lemma normalization_roundtrip (z : (P.right.obj ⦋0⦌).unop) :
    (projection.f 0).unop.hom ((inclusion.f 0).unop.hom z) = z := by
  have h := normalizedCofaceMapProjection_f_comp_inclusion P.right 0
  have hu := congrArg (fun g : rawCo.X 0 ⟶ rawCo.X 0 => g.unop) h
  simp only [unop_comp, DoldKan.PInfty_f_0, unop_id] at hu
  exact ConcreteCategory.congr_hom hu z

private lemma coaugmentation_at_zero :
    resolution.ι.f 0 = rawCoaugmentation ≫ projection.f 0 := by
  simp only [adjunctionNormalizedInjectiveResolution_ι, normalizedCoresolutionCoaugmentation,
    HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero,
    NormalizedCoaugmentation.coaugmentation_f_zero, rawCoaugmentation, Category.assoc]

private lemma normalized_value (z : (P.right.obj ⦋0⦌).unop) :
    (resolution.ι.f 0).unop.hom ((inclusion.f 0).unop.hom z) = rawDecode.hom z := by
  rw [coaugmentation_at_zero]
  change rawDecode.hom ((projection.f 0).unop.hom ((inclusion.f 0).unop.hom z)) = _
  rw [normalization_roundtrip]

private lemma normalized_unit_value : (resolution.ι.f 0).unop.hom normalizedUnit = (1 : k) :=
  (normalized_value rawUnit).trans raw_unit_value

private lemma normalized_two_value : (resolution.ι.f 0).unop.hom normalizedTwo = (2 : k) :=
  (normalized_value rawTwo).trans raw_two_value

private abbrev normalizedScalar := (normalizedCoresolutionFunctor adj).map sourceScalar

private lemma normalized_scalar_square : sourceScalar ≫ resolution.ι.f 0 =
    resolution.ι.f 0 ≫ normalizedScalar.f 0 := by
  have h := congrArg (fun g : (CochainComplex.single₀ C).obj N ⟶ normCo => g.f 0)
    (adjunctionNormalizedInjectiveResolution_ι_comp_map adj sourceScalar
      coefficient_injective coefficient_injective)
  simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using h.symm

private lemma normalized_scalar_value : (resolution.ι.f 0).unop.hom
    ((normalizedScalar.f 0).unop.hom normalizedUnit) = (2 : k) := by
  have h := congrArg (fun g : N ⟶ normCo.X 0 => g.unop) normalized_scalar_square
  simp only [unop_comp, Quiver.Hom.unop_op] at h
  have hp := ConcreteCategory.congr_hom h normalizedUnit
  change (scalar (2 : k)).hom ((resolution.ι.f 0).unop.hom normalizedUnit) =
    (resolution.ι.f 0).unop.hom ((normalizedScalar.f 0).unop.hom normalizedUnit) at hp
  rw [normalized_unit_value] at hp
  exact hp.symm.trans (mul_one 2)

private lemma normalized_coaugmentation_nonsplit :
    ¬ ∃ r : resolution.cocomplex.X 0 ⟶ N, resolution.ι.f 0 ≫ r = 𝟙 N := by
  rintro ⟨r, hr⟩
  let _ : Injective (resolution.cocomplex.X 0) := resolution.injective 0
  have h : Retract N (resolution.cocomplex.X 0) :=
    { i := resolution.ι.f 0, r := r, retract := hr }
  exact target_noninjective h.injective

example : ¬ Injective N := target_noninjective

example (n : ℕ) : Injective (F.obj ((monadPow T n).obj N)) := coefficient_injective n

example (n : ℕ) : Injective (P.right.obj ⦋n⦌) := raw_injective n

example : ¬ ∃ r : P.right.obj ⦋0⦌ ⟶ N, rawCoaugmentation ≫ r = 𝟙 N :=
  raw_coaugmentation_nonsplit

example : rawDecode.hom (rightScalar.unop.hom rawUnit) = (2 : k) := by
  rw [right_scalar_unit]
  exact raw_two_value

example : rawDecode.hom (rawScalar.unop.hom rawUnit) = (2 : k) := by
  rw [raw_scalar_eq_right, right_scalar_unit]
  exact raw_two_value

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

example : ¬ ∃ r : resolution.cocomplex.X 0 ⟶ N, resolution.ι.f 0 ≫ r = 𝟙 N :=
  normalized_coaugmentation_nonsplit

end MathlibExtTest.NormalizedAdjunctionInjectiveCoresolution
