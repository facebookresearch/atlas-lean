/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.AlternatingConst
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import MathlibExt.Algebra.Category.ModuleCat.NativeTorDimensionShiftUniverse
public import MathlibExt.Algebra.Homology.PeriodicProjectiveResolution
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# The nonsplit modulo-two sequence over ZMod4

The raw module sequence is ker(R → ZMod2) → R → ZMod2 for R=ZMod4.
The middle module is genuinely free over R, while the quotient sequence is nonsplit.
Multiplication by2 supplies both differentials of the native alternating-constant
periodic resolution; its image and kernel are both the actual even ideal.
The quotient and ideal augmentations are given independently of any Tor comparison.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex MonoidalCategory
open scoped TensorProduct ModuleCat.UniverseTensor

namespace MathlibExtTest.TorDimensionShiftZModFour

private abbrev R := ZMod 4
private abbrev M := ZMod 2
private abbrev residue : R →+* M := ZMod.castHom (by decide : 2 ∣ 4) M
private instance : Module R M := Module.compHom M residue
private abbrev MC := ModuleCat.{0} R
private abbrev U : MC := ModuleCat.of R R
private abbrev Q : MC := ModuleCat.of R M

private def twice : U ⟶ U := ModuleCat.ofHom ((2 : R) • (LinearMap.id : R →ₗ[R] R))
private def quotient : U ⟶ Q := ModuleCat.ofHom
  { toFun := residue
    map_add' := residue.map_add
    map_smul' := residue.map_mul }

private lemma twice_value (x : R) : twice.hom x = (2 : R) * x := by
  change ((2 : R) • (LinearMap.id : R →ₗ[R] R)) x = _
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]

private lemma twice_square : twice ≫ twice = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change twice.hom (twice.hom x) = 0
  rw [twice_value, twice_value, ← mul_assoc]
  have h : (2 : R) * 2 = 0 := by norm_num
  rw [h, zero_mul]

private lemma exact_twice : Function.Exact (fun x : R => (2 : R) * x)
    (fun x : R => (2 : R) * x) := by decide

private lemma periodic_exact :
    (ShortComplex.mk twice twice twice_square).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  simpa only [twice_value] using exact_twice

private lemma quotient_epi : Epi quotient :=
  (ModuleCat.epi_iff_surjective quotient).2 (ZMod.castHom_surjective (by decide : 2 ∣ 4))

private abbrev ideal := LinearMap.ker quotient.hom
private abbrev J : MC := ModuleCat.of R ideal
private abbrev inclusion : J ⟶ U := ModuleCat.ofHom ideal.subtype

private lemma inclusion_quotient : inclusion ≫ quotient = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact x.property

private def sequence : ShortComplex MC := ShortComplex.mk inclusion quotient inclusion_quotient

private lemma sequence_exact : sequence.Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  intro x
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.property

private lemma sequence_shortExact : sequence.ShortExact where
  exact := sequence_exact
  mono_f := (ModuleCat.mono_iff_injective inclusion).2 Subtype.val_injective
  epi_g := quotient_epi

private lemma residue_two : residue (2 : R) = 0 := by
  exact (map_natCast residue 2).trans (by norm_num)

private lemma sequence_nonsplit : ¬ ∃ s : Q ⟶ U, s ≫ quotient = 𝟙 Q := by
  rintro ⟨s, hs⟩
  have hz : (2 : R) • (1 : M) = 0 := by
    change residue 2 * (1 : M) = 0
    rw [residue_two, zero_mul]
  have h := s.hom.map_smul (2 : R) (1 : M)
  rw [hz, map_zero] at h
  have he : (2 : R) * s.hom (1 : M) = 0 := h.symm
  obtain ⟨x, hx⟩ := (exact_twice (s.hom (1 : M))).mp he
  have hv := ConcreteCategory.congr_hom hs (1 : M)
  change residue (s.hom (1 : M)) = (1 : M) at hv
  rw [← hx, map_mul, residue_two, zero_mul] at hv
  exact zero_ne_one hv

private lemma quotient_twice : twice ≫ quotient = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change residue (twice.hom x) = 0
  rw [twice_value, map_mul, residue_two, zero_mul]

private def idealAugmentation : U ⟶ J := ModuleCat.ofHom
  { toFun := fun x => ⟨(2 : R) * x, by
      change residue ((2 : R) * x) = 0
      rw [map_mul, residue_two, zero_mul]⟩
    map_add' := by intros; apply Subtype.ext; exact mul_add _ _ _
    map_smul' := by
      intro r x
      apply Subtype.ext
      change (2 : R) * (r * x) = r * ((2 : R) * x)
      exact mul_left_comm _ _ _ }

private lemma ideal_augmentation_value (x : R) :
    (inclusion.hom (idealAugmentation.hom x)) = (2 : R) * x := rfl

private lemma ideal_augmentation_epi : Epi idealAugmentation := by
  apply (ModuleCat.epi_iff_surjective idealAugmentation).2
  intro x
  have hx : (2 : R) * x.val = 0 := by
    have hq := x.property
    change residue x.val = 0 at hq
    revert hq
    change residue x.val = 0 → (2 : R) * x.val = 0
    have hAll : ∀ r : R, residue r = 0 → (2 : R) * r = 0 := by decide
    exact hAll x.val
  obtain ⟨r, hr⟩ := (exact_twice x.val).mp hx
  exact ⟨r, Subtype.ext hr⟩

private abbrev periodic := HomologicalComplex.alternatingConst U twice_square twice_square
  (fun _ _ => ComplexShape.down_nat_odd_add)

private instance : Projective U :=
  ModuleCat.projective_of_free (Module.Basis.singleton PUnit R)

private lemma quotient_augmentation_exact :
    (ShortComplex.mk twice quotient quotient_twice).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  have h : Function.Exact (fun r : R => (2 : R) * r) (fun r => residue r) := by decide
  simpa only [twice_value] using h

private lemma ideal_twice : twice ≫ idealAugmentation = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (2 : R) * twice.hom x = 0
  rw [twice_value, ← mul_assoc]
  have h : (2 : R) * 2 = 0 := by norm_num
  rw [h, zero_mul]

private lemma ideal_augmentation_exact :
    (ShortComplex.mk twice idealAugmentation ideal_twice).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  intro x
  constructor
  · intro hx
    have h : (2 : R) * x = 0 := congrArg Subtype.val hx
    obtain ⟨y, hy⟩ := (exact_twice x).mp h
    exact ⟨y, by simpa only [twice_value] using hy⟩
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    change (2 : R) * twice.hom y = 0
    rw [twice_value, ← mul_assoc]
    have h : (2 : R) * 2 = 0 := by norm_num
    rw [h, zero_mul]

private abbrev lift := ModuleCat.uliftFunctor.{1,0} R
private abbrev MC₁ := ModuleCat.{1} R
private abbrev U₁ : MC₁ := lift.obj U
private abbrev Q₁ : MC₁ := lift.obj Q
private abbrev J₁ : MC₁ := lift.obj J
private abbrev twice₁ := lift.map twice
private abbrev quotient₁ := lift.map quotient
private abbrev idealAugmentation₁ := lift.map idealAugmentation
private abbrev sequence₁ := sequence.map lift

private instance : Projective U₁ := by infer_instance
private instance : Module.Flat R U₁ := by infer_instance

private lemma twice₁_square : twice₁ ≫ twice₁ = 0 := by
  rw [twice₁, ← lift.map_comp, twice_square, Functor.map_zero]

private lemma periodic₁_exact :
    (ShortComplex.mk twice₁ twice₁ twice₁_square).Exact := by
  simpa only [ShortComplex.map, Functor.map_zero] using
    ModuleCat.uliftFunctor_map_exact R (ShortComplex.mk twice twice twice_square) periodic_exact

private lemma quotient₁_twice : twice₁ ≫ quotient₁ = 0 := by
  rw [twice₁, quotient₁, ← lift.map_comp, quotient_twice, Functor.map_zero]

private lemma ideal₁_twice : twice₁ ≫ idealAugmentation₁ = 0 := by
  rw [twice₁, idealAugmentation₁, ← lift.map_comp, ideal_twice, Functor.map_zero]

private lemma quotient₁_exact :
    (ShortComplex.mk twice₁ quotient₁ quotient₁_twice).Exact := by
  simpa only [ShortComplex.map, Functor.map_zero] using
    ModuleCat.uliftFunctor_map_exact R
      (ShortComplex.mk twice quotient quotient_twice) quotient_augmentation_exact

private lemma ideal₁_exact :
    (ShortComplex.mk twice₁ idealAugmentation₁ ideal₁_twice).Exact := by
  simpa only [ShortComplex.map, Functor.map_zero] using
    ModuleCat.uliftFunctor_map_exact R
      (ShortComplex.mk twice idealAugmentation ideal_twice) ideal_augmentation_exact

private lemma quotient₁_epi : Epi quotient₁ := by
  let _ : Epi quotient := quotient_epi
  infer_instance

private lemma ideal₁_epi : Epi idealAugmentation₁ := by
  let _ : Epi idealAugmentation := ideal_augmentation_epi
  infer_instance

private lemma sequence₁_shortExact : sequence₁.ShortExact := sequence_shortExact.map lift

private abbrev resolutionQ := ProjectiveResolution.ofAlternatingConst U₁
  twice₁_square twice₁_square periodic₁_exact periodic₁_exact
  quotient₁ quotient₁_twice quotient₁_exact quotient₁_epi
private abbrev resolutionJ := ProjectiveResolution.ofAlternatingConst U₁
  twice₁_square twice₁_square periodic₁_exact periodic₁_exact
  idealAugmentation₁ ideal₁_twice ideal₁_exact ideal₁_epi

private abbrev T := (tensoringLeft MC₁).obj Q₁
private abbrev tensorQ := (T.mapHomologicalComplex (ComplexShape.down ℕ)).obj resolutionQ.complex
private abbrev tensorJ := (T.mapHomologicalComplex (ComplexShape.down ℕ)).obj resolutionJ.complex

private lemma coefficient_two_zero (x : Q₁) : (2 : R) • x = 0 := by
  apply ULift.ext
  change residue 2 * x.down = 0
  rw [residue_two, zero_mul]

private lemma tensor_twice_zero : T.map twice₁ = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  intro x y
  change x ⊗ₜ[R] twice₁.hom y = 0
  have hy : twice₁.hom y = (2 : R) • y := by
    apply ULift.ext
    change twice.hom y.down = (2 : R) * y.down
    exact twice_value y.down
  rw [hy, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    coefficient_two_zero, TensorProduct.zero_tmul]

private lemma tensorQ_zero (i j : ℕ) : tensorQ.d i j = 0 := by
  by_cases hij : (ComplexShape.down ℕ).Rel i j
  · change j + 1 = i at hij
    subst i
    change T.map (resolutionQ.complex.d (j + 1) j) = 0
    rw [ProjectiveResolution.ofAlternatingConst_d_succ]
    simp only [ite_self, tensor_twice_zero]
  · change T.map (resolutionQ.complex.d i j) = 0
    rw [resolutionQ.complex.shape i j hij, Functor.map_zero]

private lemma tensorJ_zero (i j : ℕ) : tensorJ.d i j = 0 := by
  change tensorQ.d i j = 0
  exact tensorQ_zero i j

private def rawOne : T.obj U₁ :=
  (ULift.up (1 : M) : Q₁) ⊗ₜ[R] (ULift.up (1 : R) : U₁)

private def rawCycleQ : tensorQ.cycles 2 := (tensorQ.sc 2).cyclesMk rawOne (by
  change (tensorQ.d 2 ((ComplexShape.down ℕ).next 2)).hom rawOne = 0
  rw [tensorQ_zero, ModuleCat.hom_zero, LinearMap.zero_apply])
private def rawCycleJ : tensorJ.cycles 1 := (tensorJ.sc 1).cyclesMk rawOne (by
  change (tensorJ.d 1 ((ComplexShape.down ℕ).next 1)).hom rawOne = 0
  rw [tensorJ_zero, ModuleCat.hom_zero, LinearMap.zero_apply])
private def rawClassQ : tensorQ.homology 2 := (tensorQ.homologyπ 2).hom rawCycleQ
private def rawClassJ : tensorJ.homology 1 := (tensorJ.homologyπ 1).hom rawCycleJ

private def homologyQIso : tensorQ.homology 2 ≅ T.obj U₁ :=
  (tensorQ.isoHomologyπ _ 2 rfl (tensorQ_zero _ _)).symm ≪≫
    tensorQ.iCyclesIso 2 _ rfl (tensorQ_zero _ _)
private def homologyJIso : tensorJ.homology 1 ≅ T.obj U₁ :=
  (tensorJ.isoHomologyπ _ 1 rfl (tensorJ_zero _ _)).symm ≪≫
    tensorJ.iCyclesIso 1 _ rfl (tensorJ_zero _ _)

private def tensorUnitIso : T.obj U₁ ≅ Q₁ :=
  ((TensorProduct.congr (LinearEquiv.refl R Q₁)
      (ULift.moduleEquiv : U₁ ≃ₗ[R] R)).trans (TensorProduct.rid R Q₁)).toModuleIso

private lemma tensor_unit_value : tensorUnitIso.hom.hom rawOne = (ULift.up (1 : M) : Q₁) := by
  change (TensorProduct.rid R Q₁)
    (TensorProduct.map (LinearMap.id : Q₁ →ₗ[R] Q₁)
      (ULift.moduleEquiv : U₁ ≃ₗ[R] R).toLinearMap
        ((ULift.up (1 : M) : Q₁) ⊗ₜ[R] (ULift.up (1 : R) : U₁))) = _
  simp only [TensorProduct.map_tmul, TensorProduct.rid_tmul, one_smul, LinearMap.id_apply]

private lemma raw_classQ_value : homologyQIso.hom.hom rawClassQ = rawOne := by
  have h := ConcreteCategory.congr_hom
    (tensorQ.isoHomologyπ_hom_inv_id _ 2 rfl (tensorQ_zero _ _)) rawCycleQ
  change (tensorQ.isoHomologyπ _ 2 rfl (tensorQ_zero _ _)).inv.hom rawClassQ = rawCycleQ at h
  have hv := congrArg (tensorQ.iCyclesIso 2 _ rfl (tensorQ_zero _ _)).hom.hom h
  have hi := ShortComplex.i_cyclesMk (tensorQ.sc 2) rawOne _
  exact hv.trans hi

private lemma raw_classJ_value : homologyJIso.hom.hom rawClassJ = rawOne := by
  have h := ConcreteCategory.congr_hom
    (tensorJ.isoHomologyπ_hom_inv_id _ 1 rfl (tensorJ_zero _ _)) rawCycleJ
  change (tensorJ.isoHomologyπ _ 1 rfl (tensorJ_zero _ _)).inv.hom rawClassJ = rawCycleJ at h
  have hv := congrArg (tensorJ.iCyclesIso 1 _ rfl (tensorJ_zero _ _)).hom.hom h
  have hi := ShortComplex.i_cyclesMk (tensorJ.sc 1) rawOne _
  exact hv.trans hi

private abbrev Tor₂ := ((Tor MC₁ 2).obj Q₁).obj Q₁
private abbrev Tor₁ := ((Tor MC₁ 1).obj Q₁).obj J₁
private def resolutionIsoQ : Tor₂ ≅ tensorQ.homology 2 := resolutionQ.isoLeftDerivedObj T 2
private def resolutionIsoJ : Tor₁ ≅ tensorJ.homology 1 := resolutionJ.isoLeftDerivedObj T 1
private def torClass₂ : Tor₂ := resolutionIsoQ.inv.hom rawClassQ
private def torClass₁ : Tor₁ := resolutionIsoJ.inv.hom rawClassJ
private def tor₂Iso : Tor₂ ≅ Q₁ := resolutionIsoQ ≪≫ homologyQIso ≪≫ tensorUnitIso
private def tor₁Iso : Tor₁ ≅ Q₁ := resolutionIsoJ ≪≫ homologyJIso ≪≫ tensorUnitIso

private lemma tor₂_value : tor₂Iso.hom.hom torClass₂ = (ULift.up (1 : M) : Q₁) := by
  have h := ModuleCat.hom_inv_apply resolutionIsoQ rawClassQ
  change tensorUnitIso.hom.hom (homologyQIso.hom.hom
    (resolutionIsoQ.hom.hom (resolutionIsoQ.inv.hom rawClassQ))) = _
  rw [h, raw_classQ_value]
  exact tensor_unit_value

private lemma tor₁_value : tor₁Iso.hom.hom torClass₁ = (ULift.up (1 : M) : Q₁) := by
  have h := ModuleCat.hom_inv_apply resolutionIsoJ rawClassJ
  change tensorUnitIso.hom.hom (homologyJIso.hom.hom
    (resolutionIsoJ.hom.hom (resolutionIsoJ.inv.hom rawClassJ))) = _
  rw [h, raw_classJ_value]
  exact tensor_unit_value

private lemma tor₂_nonzero : torClass₂ ≠ 0 := by
  intro h
  have hv := tor₂_value
  rw [h, map_zero] at hv
  have hz := congrArg ULift.down hv
  exact zero_ne_one hz

private lemma tor₁_nonzero : torClass₁ ≠ 0 := by
  intro h
  have hv := tor₁_value
  rw [h, map_zero] at hv
  have hz := congrArg ULift.down hv
  exact zero_ne_one hz

private abbrev shift := ModuleCat.UniverseTensor.nativeTorDimensionShiftIso.{0,1}
  R Q₁ sequence₁ sequence₁_shortExact 0
private def boundaryClass : Tor₁ := shift.hom.hom torClass₂

private lemma boundary_nonzero : boundaryClass ≠ 0 := by
  intro h
  have hv := ModuleCat.inv_hom_apply shift torClass₂
  change shift.inv.hom boundaryClass = torClass₂ at hv
  rw [h, map_zero] at hv
  exact tor₂_nonzero hv.symm

private lemma unique_nonzero_coefficient (x : Q₁) (hx : x ≠ 0) :
    x = (ULift.up (1 : M) : Q₁) := by
  have h : ∀ m : M, m = 0 ∨ m = 1 := by decide
  rcases h x.down with h0 | h1
  · exact False.elim (hx (ULift.ext h0))
  · exact ULift.ext h1

private lemma boundary_value : tor₁Iso.hom.hom boundaryClass = (ULift.up (1 : M) : Q₁) := by
  apply unique_nonzero_coefficient
  intro h
  have hi := (ModuleCat.mono_iff_injective tor₁Iso.hom).mp inferInstance
  have hz : boundaryClass = 0 := hi (h.trans tor₁Iso.hom.hom.map_zero.symm)
  exact boundary_nonzero hz

private lemma boundary_eq_independent_class : boundaryClass = torClass₁ := by
  apply (ModuleCat.mono_iff_injective tor₁Iso.hom).mp inferInstance
  exact boundary_value.trans tor₁_value.symm

private abbrev largeCoefficient : MC₁ := Q₁ ⊞ Q₁
private abbrev coefficientInclusion : Q₁ ⟶ largeCoefficient := biprod.inl
private abbrev coefficientProjection : largeCoefficient ⟶ Q₁ := biprod.fst
private abbrev shiftLarge := ModuleCat.UniverseTensor.nativeTorDimensionShiftIso.{0,1}
  R largeCoefficient sequence₁ sequence₁_shortExact 0
private def largeClass₂ : ((Tor MC₁ 2).obj largeCoefficient).obj Q₁ :=
  (((Tor MC₁ 2).map coefficientInclusion).app Q₁).hom torClass₂
private def largeBoundaryClass : ((Tor MC₁ 1).obj largeCoefficient).obj J₁ :=
  shiftLarge.hom.hom largeClass₂

private lemma coefficient_boundary_projection :
    (((Tor MC₁ 1).map coefficientProjection).app J₁).hom largeBoundaryClass = torClass₁ := by
  have hn := ModuleCat.UniverseTensor.nativeTorConnecting_naturality_coefficient.{0,1}
    R coefficientInclusion sequence₁ sequence₁_shortExact 1
  have hv := ConcreteCategory.congr_hom hn torClass₂
  change shiftLarge.hom.hom largeClass₂ =
    (((Tor MC₁ 1).map coefficientInclusion).app J₁).hom boundaryClass at hv
  have hp : ((Tor MC₁ 1).map coefficientInclusion).app J₁ ≫
      ((Tor MC₁ 1).map coefficientProjection).app J₁ = 𝟙 Tor₁ := by
    have h := congrArg (fun t => t.app J₁)
      ((Tor MC₁ 1).map_comp coefficientInclusion coefficientProjection).symm
    simpa only [biprod.inl_fst, Functor.map_id, NatTrans.id_app, NatTrans.comp_app] using h
  have hx := ConcreteCategory.congr_hom hp boundaryClass
  change (((Tor MC₁ 1).map coefficientProjection).app J₁).hom
    ((((Tor MC₁ 1).map coefficientInclusion).app J₁).hom boundaryClass) = boundaryClass at hx
  change (((Tor MC₁ 1).map coefficientProjection).app J₁).hom
    (shiftLarge.hom.hom largeClass₂) = torClass₁
  exact (congrArg (((Tor MC₁ 1).map coefficientProjection).app J₁).hom hv).trans
    (hx.trans boundary_eq_independent_class)

example : sequence.ShortExact := sequence_shortExact
example : ¬ ∃ s : Q ⟶ U, s ≫ quotient = 𝟙 Q := sequence_nonsplit
example : twice.hom (1 : R) = (2 : R) ∧ (2 : R) ≠ 0 := by
  refine ⟨?_, by decide⟩
  simpa only [mul_one] using twice_value (1 : R)
example : (inclusion.hom (idealAugmentation.hom 1)) = (2 : R) := by
  simpa only [mul_one] using ideal_augmentation_value (1 : R)
example (n : ℕ) : Projective (resolutionQ.complex.X n) := resolutionQ.projective n
example : tor₂Iso.hom.hom torClass₂ = (ULift.up (1 : M) : Q₁) := tor₂_value
example : tor₁Iso.hom.hom torClass₁ = (ULift.up (1 : M) : Q₁) := tor₁_value
example : torClass₂ ≠ 0 := tor₂_nonzero
example : torClass₁ ≠ 0 := tor₁_nonzero
example : (ModuleCat.UniverseTensor.nativeTorConnecting.{0,1}
    R Q₁ sequence₁ sequence₁_shortExact 1).hom torClass₂ = torClass₁ := by
  exact boundary_eq_independent_class
example : boundaryClass ≠ 0 := boundary_nonzero
example : tor₁Iso.hom.hom
    ((((Tor MC₁ 1).map coefficientProjection).app J₁).hom largeBoundaryClass) =
      (ULift.up (1 : M) : Q₁) := by
  rw [coefficient_boundary_projection]
  exact tor₁_value

end MathlibExtTest.TorDimensionShiftZModFour
