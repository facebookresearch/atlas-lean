/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.LeftDerived.HorseshoeBoundaryChoice
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The nonsplit multiplication-by-three Tor boundary

The sequence ℤ --×3→ ℤ → ℤ/3 is short exact and has no section. Tensoring
with ℤ/3 gives a nonzero degree-one boundary. A genuine chosen resolution
of ℤ/3 supplies a lift of the quotient map and then a lift of its triple.
These maps form the tensor cycle before any derived comparison or boundary
is applied. The native horseshoe boundary sends its class to the negative
unit modulo three. Doubling the coefficient maps detects the naturality
square and distinguishes the image from the opposite sign.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

namespace NonSplitTorBoundaryTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev N : C := ModuleCat.of ℤ (ZMod 3)
private abbrev three : Z ⟶ Z := (3 : ℤ) • 𝟙 Z
private abbrev quotient : Z ⟶ N :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (ZMod 3) 1)

private lemma three_apply (z : ℤ) : three.hom z = 3 * z := by
  change (3 : ℤ) • z = 3 * z
  exact zsmul_eq_mul _ _

private lemma quotient_apply (z : ℤ) : quotient.hom z = (z : ZMod 3) := by
  simp only [quotient, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
  simp

private lemma three_quotient : three ≫ quotient = 0 := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext (fun z : ℤ => ?_)
  change quotient.hom (three.hom z) = 0
  rw [three_apply, quotient_apply]
  have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  simp [h3]

private abbrev S : ShortComplex C := ShortComplex.mk three quotient three_quotient

private lemma sequence_exact : S.Exact := by
  apply (ShortComplex.moduleCat_exact_iff S).mpr
  intro z hz
  have hc : (z : ZMod 3) = 0 := (quotient_apply z).symm.trans hz
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp hc
  exact ⟨w, (three_apply w).trans hw.symm⟩

private instance : Mono three := by
  apply (ModuleCat.mono_iff_injective three).mpr
  intro a b h
  have hab : 3 * a = 3 * b := (three_apply a).symm.trans (h.trans (three_apply b))
  exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) hab

private instance : Epi quotient := by
  apply (ModuleCat.epi_iff_surjective quotient).mpr
  intro a
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (n := 3) a
  exact ⟨z, (quotient_apply z).trans hz⟩

private lemma sequence_shortExact : S.ShortExact where
  exact := sequence_exact
  mono_f := inferInstance
  epi_g := inferInstance

private lemma sequence_nonsplit : ¬ ∃ s : N ⟶ Z, s ≫ quotient = 𝟙 N := by
  rintro ⟨s, hs⟩
  have h3 : (3 : ℤ) • s.hom (1 : ZMod 3) = 0 := by
    rw [← s.hom.map_smul]
    have h : (3 : ℤ) • (1 : ZMod 3) = 0 := by decide
    rw [h, map_zero]
  have hz : s.hom (1 : ZMod 3) = 0 := by
    change 3 * s.hom (1 : ZMod 3) = 0 at h3
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  have h := ConcreteCategory.congr_hom hs (1 : ZMod 3)
  change quotient.hom (s.hom (1 : ZMod 3)) = 1 at h
  rw [hz, map_zero] at h
  exact (by decide : (0 : ZMod 3) ≠ 1) h

private abbrev F : C ⥤ C := (curriedTensor C).obj N
private instance : F.Additive := inferInstance
private instance : PreservesFiniteColimits F := inferInstance
private instance : Projective Z := inferInstance

private lemma tensor_three_zero : F.map three = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a z
  change a ⊗ₜ[ℤ] ((3 : ℤ) • z) = 0
  rw [TensorProduct.tmul_smul]
  have h : (3 : ℤ) • a = 0 := by
    change (3 : ℤ) • (a : ZMod 3) = 0
    rw [zsmul_eq_mul]
    have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    simp [h3]
  exact (congrArg (fun n : N => n ⊗ₜ[ℤ] z)
    (int_smul_eq_zsmul (ModuleCat.isModule N) (3 : ℤ) a)).trans (by
      rw [h, TensorProduct.zero_tmul])

private abbrev P₁ : ProjectiveResolution Z := ProjectiveResolution.self Z
private abbrev P₃ : ProjectiveResolution N := projectiveResolution N

private abbrev augmentation₁ : P₁.complex.X 0 ⟶ Z := P₁.π.f 0
private abbrev augmentation₃ : P₃.complex.X 0 ⟶ N := P₃.π.f 0

private instance : Epi augmentation₃ :=
  epi_of_isColimit_cofork P₃.isColimitCokernelCofork

private lemma resolution_exact₃ :
    (ShortComplex.mk (P₃.complex.d 1 0) augmentation₃
      (show P₃.complex.d 1 0 ≫ augmentation₃ = 0 from
        P₃.complex_d_comp_π_f_zero)).Exact := P₃.exact₀

-- The lift and its triple are chosen from the actual projective/exact data.
-- No inverse of a derived comparison or of the tested boundary supplies them.
private abbrev a₀ : Z ⟶ P₃.complex.X 0 := Projective.factorThru quotient augmentation₃
private lemma a₀_augmentation : a₀ ≫ augmentation₃ = quotient :=
  Projective.factorThru_comp quotient augmentation₃

private lemma triple_lift_cycle : (three ≫ a₀) ≫ augmentation₃ = 0 := by
  rw [Category.assoc, a₀_augmentation, three_quotient]

private abbrev a₁ : Z ⟶ P₃.complex.X 1 :=
  resolution_exact₃.liftFromProjective (three ≫ a₀) triple_lift_cycle

private lemma a₁_d : a₁ ≫ P₃.complex.d 1 0 = three ≫ a₀ :=
  resolution_exact₃.liftFromProjective_comp _ _

private abbrev H := ProjectiveResolution.horseshoe sequence_shortExact P₁ P₃
private abbrev hH : H.Spec := ProjectiveResolution.horseshoe_spec sequence_shortExact P₁ P₃
private abbrev augmentation₂ : H.middle.complex.X 0 ⟶ Z := H.middle.π.f 0
private abbrev K₁ := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P₁.complex
private abbrev K₃ := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P₃.complex
private abbrev hMF := H.mapped_shortExact hH F

private abbrev sectionAt (n : ℕ) : P₃.complex.X n ⟶ H.middle.complex.X n :=
  biprod.inr ≫ (hH.middleXIso n).inv
private abbrev retractAt (n : ℕ) : H.middle.complex.X n ⟶ P₁.complex.X n :=
  (hH.middleXIso n).hom ≫ biprod.fst

private lemma section_projection (n : ℕ) : sectionAt n ≫ H.p.f n = 𝟙 _ := by
  rw [sectionAt, Category.assoc, hH.p_f n, biprod.inr_snd]

private lemma inclusion_retract (n : ℕ) : H.i.f n ≫ retractAt n = 𝟙 _ := by
  rw [retractAt, ← Category.assoc, hH.i_f n, biprod.inl_fst]

private lemma middle_decomposition (n : ℕ) :
    retractAt n ≫ H.i.f n + H.p.f n ≫ sectionAt n = 𝟙 _ := by
  let e := hH.middleXIso n
  have hi : H.i.f n = biprod.inl ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hH.i_f n
  have hp : H.p.f n = e.hom ≫ biprod.snd := by
    apply (cancel_epi e.inv).mp
    simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using hH.p_f n
  change (e.hom ≫ biprod.fst) ≫ H.i.f n + H.p.f n ≫ (biprod.inr ≫ e.inv) = _
  rw [hi, hp]
  calc
    _ = e.hom ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫ e.inv := by
      simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    _ = 𝟙 _ := by rw [biprod.total]; simp

private abbrev middleBoundary : Z ⟶ H.middle.complex.X 0 :=
  (a₁ ≫ sectionAt 1) ≫ H.middle.complex.d 1 0
private abbrev leftBoundary : Z ⟶ P₁.complex.X 0 := middleBoundary ≫ retractAt 0
private abbrev boundaryInteger : Z ⟶ Z := leftBoundary ≫ augmentation₁
private abbrev augmentationLift : Z ⟶ Z := a₀ ≫ sectionAt 0 ≫ augmentation₂

private lemma middleBoundary_projection : middleBoundary ≫ H.p.f 0 = three ≫ a₀ := by
  calc
    _ = a₁ ≫ sectionAt 1 ≫ (H.middle.complex.d 1 0 ≫ H.p.f 0) := by
      simp only [middleBoundary, Category.assoc]
    _ = a₁ ≫ sectionAt 1 ≫ (H.p.f 1 ≫ P₃.complex.d 1 0) :=
      congrArg (fun f => a₁ ≫ sectionAt 1 ≫ f) (H.p.comm 1 0).symm
    _ = a₁ ≫ P₃.complex.d 1 0 := by
      rw [← Category.assoc (sectionAt 1), section_projection, Category.id_comp]
    _ = _ := a₁_d

private lemma middleBoundary_augmentation : middleBoundary ≫ augmentation₂ = 0 := by
  have hπ : H.middle.complex.d 1 0 ≫ augmentation₂ = 0 :=
    H.middle.complex_d_comp_π_f_zero
  rw [middleBoundary, Category.assoc, hπ, comp_zero]

private lemma middleBoundary_decomposition :
    middleBoundary = leftBoundary ≫ H.i.f 0 + three ≫ a₀ ≫ sectionAt 0 := by
  calc
    _ = middleBoundary ≫ (retractAt 0 ≫ H.i.f 0 + H.p.f 0 ≫ sectionAt 0) := by
      rw [middle_decomposition, Category.comp_id]
    _ = _ := by
      simp only [Preadditive.comp_add, ← Category.assoc,
        middleBoundary_projection, leftBoundary]

private lemma augmentationLift_quotient : augmentationLift ≫ quotient = quotient := by
  have hπ : H.p.f 0 ≫ augmentation₃ = augmentation₂ ≫ quotient :=
    H.p_f_zero_comp_π
  calc
    _ = a₀ ≫ sectionAt 0 ≫ (augmentation₂ ≫ quotient) := by
      simp only [augmentationLift, Category.assoc]
    _ = a₀ ≫ sectionAt 0 ≫ (H.p.f 0 ≫ augmentation₃) :=
      congrArg (fun f => a₀ ≫ sectionAt 0 ≫ f) hπ.symm
    _ = a₀ ≫ augmentation₃ := by
      rw [← Category.assoc (sectionAt 0), section_projection, Category.id_comp]
    _ = _ := a₀_augmentation

private lemma boundary_integer_relation :
    boundaryInteger ≫ three + three ≫ augmentationLift = 0 := by
  have hπ : H.i.f 0 ≫ augmentation₂ = augmentation₁ ≫ three :=
    H.i_f_zero_comp_π
  calc
    _ = (leftBoundary ≫ H.i.f 0 + three ≫ a₀ ≫ sectionAt 0) ≫ augmentation₂ := by
      simp only [boundaryInteger, augmentationLift, Preadditive.add_comp,
        Category.assoc, hπ]
    _ = middleBoundary ≫ augmentation₂ :=
      congrArg (fun f : Z ⟶ H.middle.complex.X 0 => f ≫ augmentation₂)
        middleBoundary_decomposition.symm
    _ = 0 := middleBoundary_augmentation

private lemma boundary_integer_value : boundaryInteger.hom 1 = -augmentationLift.hom 1 := by
  have h := ConcreteCategory.congr_hom boundary_integer_relation (1 : ℤ)
  change three.hom (boundaryInteger.hom 1) + augmentationLift.hom (three.hom 1) = 0 at h
  rw [three_apply, three_apply] at h
  have hv : augmentationLift.hom (3 * 1) = 3 * augmentationLift.hom 1 := by
    let f : ℤ →ₗ[ℤ] ℤ := augmentationLift.hom
    simpa [f, zsmul_eq_mul] using f.map_smul (3 : ℤ) (1 : ℤ)
  rw [hv] at h
  linarith

private lemma augmentation_lift_mod_three : (augmentationLift.hom 1 : ZMod 3) = 1 := by
  have h := ConcreteCategory.congr_hom augmentationLift_quotient (1 : ℤ)
  change quotient.hom (augmentationLift.hom 1) = quotient.hom 1 at h
  calc
    (augmentationLift.hom 1 : ZMod 3) = quotient.hom (augmentationLift.hom 1) :=
      (quotient_apply _).symm
    _ = quotient.hom 1 := h
    _ = 1 := by simpa using quotient_apply 1

private lemma boundary_integer_mod_three : (boundaryInteger.hom 1 : ZMod 3) = -1 := by
  rw [boundary_integer_value, Int.cast_neg, augmentation_lift_mod_three]

private abbrev sourceRepresentative : F.obj Z ⟶ K₃.X 1 := F.map a₁
private abbrev middleRepresentative : F.obj Z ⟶ (H.mapped F).X₂.X 1 :=
  F.map (a₁ ≫ sectionAt 1)
private abbrev targetRepresentative : F.obj Z ⟶ K₁.X 0 := F.map leftBoundary

private lemma sourceRepresentative_cycle : sourceRepresentative ≫ K₃.d 1 0 = 0 := by
  change F.map a₁ ≫ F.map (P₃.complex.d 1 0) = 0
  rw [← F.map_comp, a₁_d, F.map_comp, tensor_three_zero, zero_comp]

private lemma middleRepresentative_projection :
    middleRepresentative ≫ (H.mapped F).g.f 1 = sourceRepresentative := by
  change F.map (a₁ ≫ sectionAt 1) ≫ F.map (H.p.f 1) = F.map a₁
  rw [← F.map_comp, Category.assoc, section_projection, Category.comp_id]

private lemma targetRepresentative_inclusion :
    targetRepresentative ≫ (H.mapped F).f.f 0 =
      middleRepresentative ≫ (H.mapped F).X₂.d 1 0 := by
  have h := F.congr_map middleBoundary_decomposition
  change F.map leftBoundary ≫ F.map (H.i.f 0) =
    F.map (a₁ ≫ sectionAt 1) ≫ F.map (H.middle.complex.d 1 0)
  simpa only [middleBoundary, Functor.map_add, Functor.map_comp,
    tensor_three_zero, zero_comp, add_zero] using h.symm

private lemma targetRepresentative_cycle : targetRepresentative ≫ K₁.d 0 0 = 0 := by
  rw [HomologicalComplex.shape _ _ _ (by simp), comp_zero]

private abbrev sourceCycleMap : F.obj Z ⟶ K₃.cycles 1 :=
  K₃.liftCycles sourceRepresentative 0 (ChainComplex.next_nat_succ 0)
    sourceRepresentative_cycle
private abbrev targetCycleMap : F.obj Z ⟶ K₁.cycles 0 :=
  K₁.liftCycles targetRepresentative 0 ChainComplex.next_nat_zero targetRepresentative_cycle
private abbrev sourceClassMap : F.obj Z ⟶ (F.leftDerived 1).obj N :=
  sourceCycleMap ≫ K₃.homologyπ 1 ≫ (P₃.isoLeftDerivedObj F 1).inv
private abbrev targetClassMap : F.obj Z ⟶ (F.leftDerived 0).obj Z :=
  targetCycleMap ≫ K₁.homologyπ 0 ≫ (P₁.isoLeftDerivedObj F 0).inv

private lemma raw_boundary_equation :
    sourceCycleMap ≫ K₃.homologyπ 1 ≫ hMF.δ 1 0 rfl =
      targetCycleMap ≫ K₁.homologyπ 0 := by
  exact hMF.δ_eq 1 0 rfl sourceRepresentative sourceRepresentative_cycle
    middleRepresentative middleRepresentative_projection
    targetRepresentative targetRepresentative_inclusion 0 ChainComplex.next_nat_zero

private lemma actual_boundary_equation :
    sourceClassMap ≫ LeftDerivedDelta.LDdelta F 0 S sequence_shortExact = targetClassMap := by
  rw [← H.delta_eq_native hH F 0]
  change (sourceCycleMap ≫ K₃.homologyπ 1 ≫ (P₃.isoLeftDerivedObj F 1).inv) ≫
      ((P₃.isoLeftDerivedObj F 1).hom ≫ hMF.δ 1 0 rfl ≫
        (P₁.isoLeftDerivedObj F 0).inv) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg (fun f => f ≫ (P₁.isoLeftDerivedObj F 0).inv) raw_boundary_equation

private lemma targetClassMap_zero_comparison :
    targetClassMap ≫ F.fromLeftDerivedZero.app Z = F.map boundaryInteger := by
  rw [P₁.fromLeftDerivedZero_eq F]
  change (targetCycleMap ≫ K₁.homologyπ 0 ≫ (P₁.isoLeftDerivedObj F 0).inv) ≫
      ((P₁.isoLeftDerivedObj F 0).hom ≫ (ChainComplex.isoHomologyι₀ K₁).hom ≫
        P₁.fromLeftDerivedZero' F) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change targetCycleMap ≫ K₁.homologyπ 0 ≫ K₁.homologyι 0 ≫
    P₁.fromLeftDerivedZero' F = F.map boundaryInteger
  have hπ : K₁.pOpcycles 0 ≫ P₁.fromLeftDerivedZero' F = F.map augmentation₁ :=
    P₁.pOpcycles_comp_fromLeftDerivedZero' F
  rw [← Category.assoc (K₁.homologyπ 0), HomologicalComplex.homology_π_ι,
    Category.assoc, hπ]
  rw [← Category.assoc, HomologicalComplex.liftCycles_i, ← F.map_comp]

private abbrev generator : F.obj Z := (1 : ZMod 3) ⊗ₜ[ℤ] (1 : ℤ)
private abbrev sourceClass : (F.leftDerived 1).obj N := sourceClassMap.hom generator
private abbrev decode : (F.leftDerived 0).obj Z ⟶ N :=
  F.fromLeftDerivedZero.app Z ≫ (ρ_ N).hom
private abbrev boundary := LeftDerivedDelta.LDdelta F 0 S sequence_shortExact

private lemma boundary_value : decode.hom (boundary.hom sourceClass) = -1 := by
  have hmap : sourceClassMap ≫ boundary ≫ F.fromLeftDerivedZero.app Z =
      F.map boundaryInteger := by
    calc
      _ = targetClassMap ≫ F.fromLeftDerivedZero.app Z := by
        rw [← Category.assoc, actual_boundary_equation]
      _ = _ := targetClassMap_zero_comparison
  have h := ConcreteCategory.congr_hom
    (congrArg (fun f => f ≫ (ρ_ N).hom) hmap) generator
  change decode.hom (boundary.hom sourceClass) =
    (ρ_ N).hom.hom (F.map boundaryInteger generator) at h
  rw [h]
  change (ρ_ N).hom.hom ((1 : ZMod 3) ⊗ₜ[ℤ] boundaryInteger.hom 1) = -1
  rw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  exact (int_smul_eq_zsmul (ModuleCat.isModule N) (boundaryInteger.hom 1)
    (1 : ZMod 3)).trans
    ((Int.smul_one_eq_cast (boundaryInteger.hom 1)).trans boundary_integer_mod_three)

private lemma sourceClass_nonzero : sourceClass ≠ 0 := by
  intro h
  have hb := boundary_value
  rw [h, map_zero, map_zero] at hb
  exact (by decide : (0 : ZMod 3) ≠ -1) hb

private lemma boundary_nonzero : boundary.hom sourceClass ≠ 0 := by
  intro h
  have hb := boundary_value
  rw [h, map_zero] at hb
  exact (by decide : (0 : ZMod 3) ≠ -1) hb

private lemma leftDerived_zero_three : (F.leftDerived 0).map three = 0 := by
  apply (cancel_mono (F.fromLeftDerivedZero.app Z)).mp
  calc
    _ = F.fromLeftDerivedZero.app Z ≫ F.map three :=
      F.fromLeftDerivedZero.naturality three
    _ = 0 := by rw [tensor_three_zero, comp_zero]
    _ = (0 : (F.leftDerived 0).obj Z ⟶ (F.leftDerived 0).obj Z) ≫
        F.fromLeftDerivedZero.app Z := zero_comp.symm

private instance : Mono boundary := by
  obtain ⟨w, h⟩ := LeftDerivedDelta.LDexact_C F 0 S sequence_shortExact
  have hz : (F.leftDerived 1).map S.g = 0 :=
    (F.isZero_leftDerived_obj_projective_succ 0 Z).eq_of_src _ _
  exact h.mono_g hz

private instance : Epi boundary := by
  obtain ⟨w, h⟩ := LeftDerivedDelta.LDexact_A F 0 S sequence_shortExact
  exact h.epi_f leftDerived_zero_three

private instance : IsIso boundary := isIso_of_mono_of_epi boundary

private def doubling : S ⟶ S :=
  ShortComplex.Hom.mk ((2 : ℤ) • 𝟙 Z) ((2 : ℤ) • 𝟙 Z) ((2 : ℤ) • 𝟙 N)
    (by
      apply ModuleCat.hom_ext
      refine LinearMap.ext (fun z : ℤ => ?_)
      change three.hom ((2 : ℤ) • z) = (2 : ℤ) • three.hom z
      exact three.hom.map_smul (2 : ℤ) z)
    (by
      apply ModuleCat.hom_ext
      refine LinearMap.ext (fun z : ℤ => ?_)
      change quotient.hom ((2 : ℤ) • z) = (2 : ℤ) • quotient.hom z
      exact quotient.hom.map_smul (2 : ℤ) z)

private lemma doubling_source_map :
    (F.leftDerived 1).map doubling.τ₃ = (2 : ℤ) • 𝟙 ((F.leftDerived 1).obj N) := by
  change (F.leftDerived 1).map ((2 : ℤ) • 𝟙 N) = _
  rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]

private lemma doubling_target_map :
    (F.leftDerived 0).map doubling.τ₁ = (2 : ℤ) • 𝟙 ((F.leftDerived 0).obj Z) := by
  change (F.leftDerived 0).map ((2 : ℤ) • 𝟙 Z) = _
  rw [CategoryTheory.Functor.map_zsmul, CategoryTheory.Functor.map_id]

private lemma boundary_doubling_naturality :
    (F.leftDerived 1).map doubling.τ₃ ≫ boundary =
      boundary ≫ (F.leftDerived 0).map doubling.τ₁ :=
  LeftDerivedDelta.LDdelta_natural F 0 S S doubling sequence_shortExact sequence_shortExact

private abbrev doubledClass : (F.leftDerived 1).obj N :=
  ((F.leftDerived 1).map doubling.τ₃).hom sourceClass

private lemma doubledClass_value : decode.hom (boundary.hom doubledClass) = 1 := by
  have h := ConcreteCategory.congr_hom boundary_doubling_naturality sourceClass
  change boundary.hom doubledClass =
    ((F.leftDerived 0).map doubling.τ₁).hom (boundary.hom sourceClass) at h
  rw [doubling_target_map] at h
  change boundary.hom doubledClass = (2 : ℤ) • boundary.hom sourceClass at h
  have hsmul : decode.hom ((2 : ℤ) • boundary.hom sourceClass) =
      (2 : ℤ) • decode.hom (boundary.hom sourceClass) :=
    _root_.map_zsmul decode.hom (2 : ℤ) (boundary.hom sourceClass)
  calc
    _ = decode.hom ((2 : ℤ) • boundary.hom sourceClass) := congrArg decode.hom h
    _ = (2 : ℤ) • decode.hom (boundary.hom sourceClass) := hsmul
    _ = 1 := by rw [boundary_value]; decide

private lemma doubledClass_nonzero : doubledClass ≠ 0 := by
  intro h
  have hv := doubledClass_value
  rw [h, map_zero, map_zero] at hv
  exact (by decide : (0 : ZMod 3) ≠ 1) hv

private lemma raw_cycle_nonzero : sourceRepresentative.hom generator ≠ 0 := by
  intro h
  apply sourceClass_nonzero
  have hc : sourceCycleMap.hom generator = 0 := by
    apply (ModuleCat.mono_iff_injective (K₃.iCycles 1)).mp inferInstance
    have hi := ConcreteCategory.congr_hom
      (K₃.liftCycles_i sourceRepresentative 0 (ChainComplex.next_nat_succ 0)
        sourceRepresentative_cycle) generator
    change (K₃.iCycles 1).hom (sourceCycleMap.hom generator) =
      sourceRepresentative.hom generator at hi
    rw [hi, h, map_zero]
  change (P₃.isoLeftDerivedObj F 1).inv.hom
    ((K₃.homologyπ 1).hom (sourceCycleMap.hom generator)) = 0
  rw [hc, map_zero, map_zero]

example : S.ShortExact := sequence_shortExact

example : ¬ ∃ s : N ⟶ Z, s ≫ quotient = 𝟙 N := sequence_nonsplit

example : sourceRepresentative.hom generator ≠ 0 := raw_cycle_nonzero

example : sourceClass ≠ 0 := sourceClass_nonzero

example : IsIso boundary := inferInstance

example : decode.hom (boundary.hom sourceClass) = (2 : ZMod 3) := by
  rw [boundary_value]
  decide

example : boundary.hom sourceClass ≠ 0 := boundary_nonzero

example : decode.hom (boundary.hom sourceClass) ≠ (1 : ZMod 3) := by
  rw [boundary_value]
  decide

example : (F.leftDerived 1).map doubling.τ₃ ≫ boundary =
    boundary ≫ (F.leftDerived 0).map doubling.τ₁ := boundary_doubling_naturality

example : decode.hom (boundary.hom doubledClass) = (1 : ZMod 3) := doubledClass_value

example : boundary.hom doubledClass ≠ boundary.hom sourceClass := by
  intro h
  have hv := congrArg decode.hom h
  rw [doubledClass_value, boundary_value] at hv
  exact (by decide : (1 : ZMod 3) ≠ -1) hv

end NonSplitTorBoundaryTests
