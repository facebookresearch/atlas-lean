/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.TensorCoefficient.LongExact
public import MathlibExt.CategoryTheory.Abelian.Projective.PresentationComplex
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Tactic.FinCases

/-!
# A nonzero coefficient connecting map over ZMod 4

The nonsplit coefficient sequence is `ZMod 2 → ZMod 4 → ZMod 2`, with doubling
and reduction as maps of `ZMod 4`-modules. The two-term chain complex has
differential multiplication by `2`. The quotient-coefficient cycle `1` lifts
to `1` in the middle coefficient module, whose boundary is `2`, the inclusion
of `1`. The connecting map therefore sends its class to the nonzero class `1`
in `ZMod 2`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ZeroObject

namespace MathlibExtTest.TensorCoefficientZMod

abbrev R4 := ZMod 4

/-- The original name for the four-element coefficient ring. -/
abbrev Ring := R4

def reduction : R4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

instance binaryModule : Module R4 (ZMod 2) := Module.compHom (ZMod 2) reduction

abbrev binary : ModuleCat.{0} R4 := ModuleCat.of R4 (ZMod 2)
abbrev regular : ModuleCat.{0} R4 := ModuleCat.of R4 R4

def doubledInteger : ℤ →+ R4 where
  toFun z := z • (2 : R4)
  map_zero' := zero_zsmul _
  map_add' := fun x y => add_zsmul (2 : R4) x y

def doubledIntegerKilled : {f : ℤ →+ R4 // f 2 = 0} :=
  ⟨doubledInteger, by
    change (2 : ℤ) • (2 : R4) = 0
    norm_num
    exact (by decide : (4 : R4) = 0)⟩

/-- The ZMod 4-linear injection sends a residue class modulo two to twice its lift modulo four. -/
abbrev inclusion : binary ⟶ regular :=
  ModuleCat.ofHom ((ZMod.lift 2 doubledIntegerKilled).toZModLinearMap 4)

/-- The ZMod 4-linear quotient map is reduction modulo two. -/
abbrev quotient : regular ⟶ binary :=
  ModuleCat.ofHom (reduction.toAddMonoidHom.toZModLinearMap 4)

theorem inclusion_zero : inclusion.hom (0 : ZMod 2) = 0 := map_zero _

theorem inclusion_one : inclusion.hom (1 : ZMod 2) = 2 := by
  change ZMod.lift 2 doubledIntegerKilled ((1 : ℤ) : ZMod 2) = 2
  rw [ZMod.lift_coe]
  change (1 : ℤ) • (2 : R4) = 2
  exact one_zsmul _

theorem quotient_one : quotient.hom (1 : R4) = 1 := map_one reduction
theorem quotient_two : quotient.hom (2 : R4) = 0 := by
  change reduction (2 : R4) = 0
  rw [map_ofNat]
  decide

theorem inclusion_quotient : inclusion ≫ quotient = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  fin_cases x
  · change quotient.hom (inclusion.hom (0 : ZMod 2)) = 0
    exact (congrArg quotient.hom inclusion_zero).trans quotient.hom.map_zero
  · change quotient.hom (inclusion.hom (1 : ZMod 2)) = 0
    exact (congrArg quotient.hom inclusion_one).trans quotient_two

/-- The coefficient short complex is ZMod 2 → ZMod 4 → ZMod 2. -/
abbrev sequence : ShortComplex (ModuleCat.{0} R4) :=
  ShortComplex.mk inclusion quotient inclusion_quotient

theorem inclusion_injective : Function.Injective inclusion.hom := by
  intro x y h
  fin_cases x <;> fin_cases y
  · rfl
  · change inclusion.hom (0 : ZMod 2) = inclusion.hom (1 : ZMod 2) at h
    have h02 : (0 : R4) = 2 := inclusion_zero.symm.trans (h.trans inclusion_one)
    exact False.elim ((by decide : (0 : R4) ≠ 2) h02)
  · change inclusion.hom (1 : ZMod 2) = inclusion.hom (0 : ZMod 2) at h
    have h20 : (2 : R4) = 0 := inclusion_one.symm.trans (h.trans inclusion_zero)
    exact False.elim ((by decide : (2 : R4) ≠ 0) h20)
  · rfl

theorem quotient_surjective : Function.Surjective quotient.hom :=
  ZMod.castHom_surjective (by decide : 2 ∣ 4)

/-- The doubling/reduction coefficient sequence is short exact. -/
theorem sequence_shortExact : sequence.ShortExact where
  exact := by
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact sequence).mpr
    change Function.Exact inclusion.hom quotient.hom
    intro y
    constructor
    · intro hy
      fin_cases y
      · exact ⟨0, inclusion_zero⟩
      · have h : (1 : ZMod 2) = 0 := hy
        exact False.elim (one_ne_zero h)
      · exact ⟨1, inclusion_one⟩
      · have h : (1 : ZMod 2) = 0 := by
          change reduction (3 : R4) = 0 at hy
          have heq : reduction (3 : R4) = (1 : ZMod 2) := by decide
          exact heq.symm.trans hy
        exact False.elim (one_ne_zero h)
    · rintro ⟨x, rfl⟩
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom inclusion_quotient) x
  mono_f := (ModuleCat.mono_iff_injective inclusion).mpr inclusion_injective
  epi_g := (ModuleCat.epi_iff_surjective quotient).mpr quotient_surjective

/-- The differential on the regular ZMod 4-module is multiplication by two. -/
abbrev twice : regular ⟶ regular := ModuleCat.ofHom (LinearMap.lsmul R4 R4 (2 : R4))

/-- The two-term complex has differential multiplication by two in degrees one and zero. -/
abbrev originalComplex : ChainComplex (ModuleCat.{0} R4) ℕ :=
  ProjectiveResolution.presentationComplex
    (ShortComplex.mk twice (0 : regular ⟶ (0 : ModuleCat.{0} R4)) (by exact comp_zero))

theorem originalComplex_d : originalComplex.d 1 0 = twice :=
  ProjectiveResolution.presentationComplex_d_zero _

theorem originalComplex_terms_flat (n : ℕ) : Module.Flat R4 (originalComplex.X n) := by
  cases n with
  | zero => change Module.Flat R4 R4; infer_instance
  | succ n =>
    cases n with
    | zero => change Module.Flat R4 R4; infer_instance
    | succ n =>
      change Module.Flat R4 (0 : ModuleCat.{0} R4)
      let : Subsingleton (0 : ModuleCat.{0} R4) :=
        ModuleCat.subsingleton_of_isZero (isZero_zero (C := ModuleCat.{0} R4))
      let : Module.Free R4 (0 : ModuleCat.{0} R4) := Module.Free.of_subsingleton R4 _
      infer_instance

abbrev binaryComplex := (ChainComplex.TensorCoefficient.functor R4 originalComplex).obj binary
abbrev regularComplex := (ChainComplex.TensorCoefficient.functor R4 originalComplex).obj regular

theorem two_smul_binary (m : ZMod 2) : (2 : R4) • m = 0 := by
  change reduction (2 : R4) * m = 0
  rw [show reduction (2 : R4) = 0 from quotient_two, zero_mul]

/-- Tensoring the differential with ZMod 2 gives the zero map. -/
theorem binaryComplex_d : binaryComplex.d 1 0 = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m a
  change R4 at a
  change (binaryComplex.d 1 0).hom (m ⊗ₜ[R4] a) = 0
  have h := ChainComplex.TensorCoefficient.differential_tmul R4 originalComplex binary 1 0 m a
  have hd : (originalComplex.d 1 0).hom a = (2 : R4) * a := by
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom originalComplex_d) a
  have hz : (m ⊗ₜ[R4] ((2 : R4) * a)) = 0 := by
    apply (TensorProduct.rid R4 (ZMod 2)).injective
    change ((2 : R4) * a) • m = 0
    rw [mul_smul, two_smul_binary]
  exact h.trans ((congrArg (fun a : R4 => m ⊗ₜ[R4] a) hd).trans hz)

/-- The tensor of one with one in the quotient-coefficient degree-zero term is nonzero. -/
theorem binaryUnit_ne_zero : ((1 : ZMod 2) ⊗ₜ[R4] (1 : R4)) ≠ 0 := by
  intro h
  have h' := congrArg (TensorProduct.rid R4 (ZMod 2)) h
  have hone : (1 : ZMod 2) = 0 := by
    simpa only [TensorProduct.rid_tmul, one_smul, map_zero] using h'
  exact one_ne_zero hone

/-- The tensor of one with one is a degree-one quotient-coefficient cycle. -/
def quotientCycleMap : regular ⟶ binaryComplex.cycles 1 :=
  binaryComplex.liftCycles
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R4 _ ((1 : ZMod 2) ⊗ₜ[R4] (1 : R4))))
    0 ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
      (by rw [binaryComplex_d]; exact comp_zero)

def quotientClassMap : regular ⟶ binaryComplex.homology 1 :=
  quotientCycleMap ≫ binaryComplex.homologyπ 1

def quotientClass : binaryComplex.homology 1 := quotientClassMap.hom 1

/-- The target class is the degree-zero homology class of the tensor of one with one. -/
def targetClassMap : regular ⟶ binaryComplex.homology 0 :=
  ModuleCat.ofHom
      (LinearMap.toSpanSingleton R4 _ ((1 : ZMod 2) ⊗ₜ[R4] (1 : R4))) ≫
    ChainComplex.homologyZeroClass binaryComplex

def targetClass : binaryComplex.homology 0 := targetClassMap.hom 1

/-- Tensor-unit evaluation identifies the degree-zero coefficient term with ZMod 2. -/
def unitEvaluation : binaryComplex.X 0 ⟶ binary := by
  let L : binaryComplex.X 0 →ₗ[R4] binary :=
    { toFun := fun x => TensorProduct.rid R4 (ZMod 2) x
      map_add' := fun x y => (TensorProduct.rid R4 (ZMod 2)).map_add x y
      map_smul' := fun r x => (TensorProduct.rid R4 (ZMod 2)).map_smul r x }
  exact ModuleCat.ofHom L

/-- On a pure tensor, evaluation multiplies its two residue coefficients. -/
theorem unitEvaluation_tmul (m : ZMod 2) (a : R4) :
    unitEvaluation.hom (m ⊗ₜ[R4] a) = a • m :=
  TensorProduct.rid_tmul (R := R4) m a

/-- Evaluation descends to degree-zero homology since the coefficient differential is zero. -/
def targetDetector : binaryComplex.homology 0 ⟶ binary :=
  (ChainComplex.homologyZeroIsoCokernel binaryComplex).hom ≫
    cokernel.desc (binaryComplex.d 1 0) unitEvaluation
      (by rw [binaryComplex_d]; exact zero_comp)

theorem targetDetector_class :
    ChainComplex.homologyZeroClass binaryComplex ≫ targetDetector =
      unitEvaluation := by
  rw [targetDetector, ← Category.assoc,
    ChainComplex.homologyZeroIsoCokernel_class, cokernel.π_desc]

/-- The homology detector sends the target class to one modulo two. -/
theorem targetClass_detection : targetDetector.hom targetClass = 1 := by
  let u : binaryComplex.X 0 := (1 : ZMod 2) ⊗ₜ[R4] (1 : R4)
  have hclass : targetClass = (ChainComplex.homologyZeroClass binaryComplex).hom u := by
    change (ChainComplex.homologyZeroClass binaryComplex).hom
      ((LinearMap.toSpanSingleton R4 (binaryComplex.X 0) u) (1 : R4)) = _
    exact congrArg (ChainComplex.homologyZeroClass binaryComplex).hom
      (LinearMap.toSpanSingleton_apply_one _ _ _)
  have h := congrArg (fun f : binaryComplex.X 0 ⟶ binary => f.hom u) targetDetector_class
  have hu : unitEvaluation.hom u = (1 : ZMod 2) :=
    (unitEvaluation_tmul 1 1).trans (one_smul R4 (1 : ZMod 2))
  exact (congrArg targetDetector.hom hclass).trans (h.trans hu)

theorem targetClass_ne_zero : targetClass ≠ 0 := by
  intro h
  have h1 := targetClass_detection
  rw [h, map_zero] at h1
  exact zero_ne_one h1

private theorem zeroCycle_class (x : regular ⟶ binaryComplex.X 0)
    (hx : x ≫ binaryComplex.d 0 ((ComplexShape.down ℕ).next 0) = 0) :
    binaryComplex.liftCycles x ((ComplexShape.down ℕ).next 0) rfl hx ≫
        binaryComplex.homologyπ 0 =
      x ≫ ChainComplex.homologyZeroClass binaryComplex := by
  apply (cancel_mono binaryComplex.isoHomologyι₀.hom).1
  change (binaryComplex.liftCycles x _ rfl hx ≫ binaryComplex.homologyπ 0) ≫
      binaryComplex.homologyι 0 =
    (x ≫ ChainComplex.homologyZeroClass binaryComplex) ≫ binaryComplex.isoHomologyι₀.hom
  simp only [ChainComplex.homologyZeroClass, Category.assoc,
    HomologicalComplex.homology_π_ι, HomologicalComplex.liftCycles_i_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The connecting map is computed by lifting the quotient cycle to one modulo four. -/
theorem connecting_classMap :
    quotientClassMap ≫
        ChainComplex.TensorCoefficient.connecting R4 originalComplex
          originalComplex_terms_flat sequence sequence_shortExact 0 =
      targetClassMap := by
  let x₃ : regular ⟶ binaryComplex.X 1 := ModuleCat.ofHom
    (LinearMap.toSpanSingleton R4 _ ((1 : ZMod 2) ⊗ₜ[R4] (1 : R4)))
  let x₂ : regular ⟶ regularComplex.X 1 := ModuleCat.ofHom
    (LinearMap.toSpanSingleton R4 _ ((1 : R4) ⊗ₜ[R4] (1 : R4)))
  let x₁ : regular ⟶ binaryComplex.X 0 := ModuleCat.ofHom
    (LinearMap.toSpanSingleton R4 _ ((1 : ZMod 2) ⊗ₜ[R4] (1 : R4)))
  have hx₂ : x₂ ≫ ((ChainComplex.TensorCoefficient.functor R4 originalComplex).map
      quotient).f 1 = x₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    let F := ((ChainComplex.TensorCoefficient.functor R4 originalComplex).map quotient).f 1
    let u : regularComplex.X 1 := (1 : R4) ⊗ₜ[R4] (1 : R4)
    let v : binaryComplex.X 1 := (1 : ZMod 2) ⊗ₜ[R4] (1 : R4)
    change F.hom (r • u) = r • v
    have hu : F.hom u = v :=
      (ChainComplex.TensorCoefficient.map_tmul R4 originalComplex quotient 1
        (1 : R4) (show originalComplex.X 1 from (1 : R4))).trans
        (congrArg (fun a : ZMod 2 => a ⊗ₜ[R4] (1 : R4)) quotient_one)
    exact (F.hom.map_smul r u).trans (congrArg (fun z => r • z) hu)
  have hx₁ : x₁ ≫ ((ChainComplex.TensorCoefficient.functor R4 originalComplex).map
      inclusion).f 0 = x₂ ≫ regularComplex.d 1 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    let F := ((ChainComplex.TensorCoefficient.functor R4 originalComplex).map inclusion).f 0
    let d := regularComplex.d 1 0
    let u : binaryComplex.X 0 := (1 : ZMod 2) ⊗ₜ[R4] (1 : R4)
    let v : regularComplex.X 1 := (1 : R4) ⊗ₜ[R4] (1 : R4)
    change F.hom (r • u) = d.hom (r • v)
    have hF : F.hom u = (2 : R4) ⊗ₜ[R4] (1 : R4) :=
      (ChainComplex.TensorCoefficient.map_tmul R4 originalComplex inclusion 0
        (1 : ZMod 2) (show originalComplex.X 0 from (1 : R4))).trans
        (congrArg (fun a : R4 => a ⊗ₜ[R4] (1 : R4)) inclusion_one)
    have hD : d.hom v = (1 : R4) ⊗ₜ[R4] (2 : R4) := by
      have h := ChainComplex.TensorCoefficient.differential_tmul R4 originalComplex regular 1 0
        (1 : R4) (show originalComplex.X 1 from (1 : R4))
      have hvalue : (originalComplex.d 1 0).hom
        (show originalComplex.X 1 from (1 : R4)) =
          (show originalComplex.X 0 from (2 : R4)) := by
        have hd := congrArg (fun f : regular ⟶ regular => f.hom (1 : R4)) originalComplex_d
        exact hd.trans (mul_one (2 : R4))
      exact h.trans (congrArg (fun a : R4 => (1 : R4) ⊗ₜ[R4] a) hvalue)
    have hTensor : (2 : R4) ⊗ₜ[R4] (1 : R4) = (1 : R4) ⊗ₜ[R4] (2 : R4) := by
      apply (TensorProduct.rid R4 R4).injective
      simp only [TensorProduct.rid_tmul, smul_eq_mul, mul_one, one_mul]
    have hu : F.hom u = d.hom v := hF.trans (hTensor.trans hD.symm)
    exact (F.hom.map_smul r u).trans
      ((congrArg (fun z => r • z) hu).trans (d.hom.map_smul r v).symm)
  have h := ChainComplex.TensorCoefficient.connecting_eq R4 originalComplex
    originalComplex_terms_flat sequence sequence_shortExact 0
    x₃ (by change x₃ ≫ binaryComplex.d 1 0 = 0; rw [binaryComplex_d]; exact comp_zero) x₂ hx₂ x₁ hx₁
  exact h.trans (zeroCycle_class x₁ _)

/-- The connecting map sends the quotient unit class to the target unit class. -/
theorem connecting_quotientClass :
    (ChainComplex.TensorCoefficient.connecting R4 originalComplex
      originalComplex_terms_flat sequence sequence_shortExact 0).hom quotientClass =
        targetClass := by
  exact congrArg (fun f : regular ⟶ binaryComplex.homology 0 => f.hom (1 : R4))
    connecting_classMap

/-- The connecting morphism is nonzero because its unit-class image is detected as one. -/
theorem connecting_ne_zero :
    ChainComplex.TensorCoefficient.connecting R4 originalComplex
      originalComplex_terms_flat sequence sequence_shortExact 0 ≠ 0 := by
  intro h
  let δ := ChainComplex.TensorCoefficient.connecting R4 originalComplex
    originalComplex_terms_flat sequence sequence_shortExact 0
  have hδ : δ = (0 : binaryComplex.homology 1 ⟶ binaryComplex.homology 0) := h
  have hvalue : δ.hom quotientClass =
      (0 : binaryComplex.homology 1 ⟶ binaryComplex.homology 0).hom quotientClass :=
    congrArg (fun f : binaryComplex.homology 1 ⟶ binaryComplex.homology 0 => f.hom quotientClass) hδ
  have hz : δ.hom quotientClass = 0 := hvalue.trans rfl
  exact targetClass_ne_zero (connecting_quotientClass.symm.trans hz)

theorem quotientClass_ne_zero : quotientClass ≠ 0 := by
  intro h
  let δ := ChainComplex.TensorCoefficient.connecting R4 originalComplex
    originalComplex_terms_flat sequence sequence_shortExact 0
  have hz : δ.hom quotientClass = 0 := (congrArg δ.hom h).trans δ.hom.map_zero
  exact targetClass_ne_zero (connecting_quotientClass.symm.trans hz)

end MathlibExtTest.TensorCoefficientZMod

end

/-!
## An odd-prime detector for the connecting sign

The coefficient sequence is `ZMod 3 → ZMod 9 → ZMod 3`, with multiplication by three
and reduction. Its tensor complexes have zero endpoint differentials and middle
boundary `1 ⊗ 3 = 3 ⊗ 1`. The quotient unit is formed as a cycle before the
connecting map is applied. Tensor-unit evaluation descends to the target homology
and reads its image as one, while the negative image reads as two modulo three.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ZeroObject

namespace MathlibExtTest.TensorCoefficientOddPrime

private abbrev R9 := ZMod 9

private def reduction : R9 →+* ZMod 3 :=
  ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)

@[instance_reducible] private def ternaryModule : Module R9 (ZMod 3) :=
  Module.compHom (ZMod 3) reduction

attribute [local instance] ternaryModule

private abbrev ternary : ModuleCat.{0} R9 := ModuleCat.of R9 (ZMod 3)
private abbrev regular : ModuleCat.{0} R9 := ModuleCat.of R9 R9

private def tripledInteger : ℤ →+ R9 where
  toFun z := z • (3 : R9)
  map_zero' := zero_zsmul _
  map_add' := fun x y => add_zsmul (3 : R9) x y

private def tripledIntegerKilled : {f : ℤ →+ R9 // f 3 = 0} :=
  ⟨tripledInteger, by
    change (3 : ℤ) • (3 : R9) = 0
    norm_num
    exact (by decide : (9 : R9) = 0)⟩

private abbrev inclusion : ternary ⟶ regular :=
  ModuleCat.ofHom ((ZMod.lift 3 tripledIntegerKilled).toZModLinearMap 9)

private abbrev quotient : regular ⟶ ternary :=
  ModuleCat.ofHom (reduction.toAddMonoidHom.toZModLinearMap 9)

private theorem inclusion_zero : inclusion.hom (0 : ZMod 3) = 0 := map_zero _

private theorem inclusion_one : inclusion.hom (1 : ZMod 3) = 3 := by
  change ZMod.lift 3 tripledIntegerKilled ((1 : ℤ) : ZMod 3) = 3
  rw [ZMod.lift_coe]
  change (1 : ℤ) • (3 : R9) = 3
  exact one_zsmul _

private theorem inclusion_two : inclusion.hom (2 : ZMod 3) = 6 := by
  change ZMod.lift 3 tripledIntegerKilled ((2 : ℤ) : ZMod 3) = 6
  rw [ZMod.lift_coe]
  change (2 : ℤ) • (3 : R9) = 6
  norm_num

private theorem quotient_one : quotient.hom (1 : R9) = 1 := map_one reduction

private theorem quotient_three : quotient.hom (3 : R9) = 0 := by
  change reduction (3 : R9) = 0
  rw [map_ofNat]
  decide

private theorem quotient_six : quotient.hom (6 : R9) = 0 := by
  change reduction (6 : R9) = 0
  rw [map_ofNat]
  decide

private theorem inclusion_quotient : inclusion ≫ quotient = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  fin_cases x
  · change quotient.hom (inclusion.hom (0 : ZMod 3)) = 0
    exact (congrArg quotient.hom inclusion_zero).trans quotient.hom.map_zero
  · change quotient.hom (inclusion.hom (1 : ZMod 3)) = 0
    exact (congrArg quotient.hom inclusion_one).trans quotient_three
  · change quotient.hom (inclusion.hom (2 : ZMod 3)) = 0
    exact (congrArg quotient.hom inclusion_two).trans quotient_six

private abbrev sequence : ShortComplex (ModuleCat.{0} R9) :=
  ShortComplex.mk inclusion quotient inclusion_quotient

private theorem inclusion_injective : Function.Injective inclusion.hom := by
  intro x y h
  fin_cases x <;> fin_cases y
  · rfl
  · have h03 : (0 : R9) = 3 := inclusion_zero.symm.trans (h.trans inclusion_one)
    exact False.elim ((by decide : (0 : R9) ≠ 3) h03)
  · have h06 : (0 : R9) = 6 := inclusion_zero.symm.trans (h.trans inclusion_two)
    exact False.elim ((by decide : (0 : R9) ≠ 6) h06)
  · have h30 : (3 : R9) = 0 := inclusion_one.symm.trans (h.trans inclusion_zero)
    exact False.elim ((by decide : (3 : R9) ≠ 0) h30)
  · rfl
  · have h36 : (3 : R9) = 6 := inclusion_one.symm.trans (h.trans inclusion_two)
    exact False.elim ((by decide : (3 : R9) ≠ 6) h36)
  · have h60 : (6 : R9) = 0 := inclusion_two.symm.trans (h.trans inclusion_zero)
    exact False.elim ((by decide : (6 : R9) ≠ 0) h60)
  · have h63 : (6 : R9) = 3 := inclusion_two.symm.trans (h.trans inclusion_one)
    exact False.elim ((by decide : (6 : R9) ≠ 3) h63)
  · rfl

private theorem quotient_surjective : Function.Surjective quotient.hom :=
  ZMod.castHom_surjective (by decide : 3 ∣ 9)

private theorem sequence_shortExact : sequence.ShortExact where
  exact := by
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact sequence).mpr
    change Function.Exact inclusion.hom quotient.hom
    intro y
    constructor
    · intro hy
      fin_cases y
      · exact ⟨0, inclusion_zero⟩
      · change reduction (1 : R9) = 0 at hy
        have hz : (1 : ZMod 3) = 0 :=
          (show reduction (1 : R9) = (1 : ZMod 3) from by decide).symm.trans hy
        exact False.elim ((by decide : (1 : ZMod 3) ≠ 0) hz)
      · change reduction (2 : R9) = 0 at hy
        have hz : (2 : ZMod 3) = 0 :=
          (show reduction (2 : R9) = (2 : ZMod 3) from by decide).symm.trans hy
        exact False.elim ((by decide : (2 : ZMod 3) ≠ 0) hz)
      · exact ⟨1, inclusion_one⟩
      · change reduction (4 : R9) = 0 at hy
        have hz : (1 : ZMod 3) = 0 :=
          (show reduction (4 : R9) = (1 : ZMod 3) from by decide).symm.trans hy
        exact False.elim ((by decide : (1 : ZMod 3) ≠ 0) hz)
      · change reduction (5 : R9) = 0 at hy
        have hz : (2 : ZMod 3) = 0 :=
          (show reduction (5 : R9) = (2 : ZMod 3) from by decide).symm.trans hy
        exact False.elim ((by decide : (2 : ZMod 3) ≠ 0) hz)
      · exact ⟨2, inclusion_two⟩
      · change reduction (7 : R9) = 0 at hy
        have hz : (1 : ZMod 3) = 0 :=
          (show reduction (7 : R9) = (1 : ZMod 3) from by decide).symm.trans hy
        exact False.elim ((by decide : (1 : ZMod 3) ≠ 0) hz)
      · change reduction (8 : R9) = 0 at hy
        have hz : (2 : ZMod 3) = 0 :=
          (show reduction (8 : R9) = (2 : ZMod 3) from by decide).symm.trans hy
        exact False.elim ((by decide : (2 : ZMod 3) ≠ 0) hz)
    · rintro ⟨x, rfl⟩
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom inclusion_quotient) x
  mono_f := (ModuleCat.mono_iff_injective inclusion).mpr inclusion_injective
  epi_g := (ModuleCat.epi_iff_surjective quotient).mpr quotient_surjective

/-- The regular differential is multiplication by three modulo nine. -/
private abbrev triple : regular ⟶ regular := ModuleCat.ofHom (LinearMap.lsmul R9 R9 (3 : R9))

/-- The two-term complex has multiplication by three from degree one to degree zero. -/
private abbrev originalComplex : ChainComplex (ModuleCat.{0} R9) ℕ :=
  ProjectiveResolution.presentationComplex
    (ShortComplex.mk triple (0 : regular ⟶ (0 : ModuleCat.{0} R9)) (by exact comp_zero))

private theorem originalComplex_d : originalComplex.d 1 0 = triple :=
  ProjectiveResolution.presentationComplex_d_zero _

private theorem originalComplex_terms_flat (n : ℕ) : Module.Flat R9 (originalComplex.X n) := by
  cases n with
  | zero => change Module.Flat R9 R9; infer_instance
  | succ n =>
    cases n with
    | zero => change Module.Flat R9 R9; infer_instance
    | succ n =>
      change Module.Flat R9 (0 : ModuleCat.{0} R9)
      let : Subsingleton (0 : ModuleCat.{0} R9) :=
        ModuleCat.subsingleton_of_isZero (isZero_zero (C := ModuleCat.{0} R9))
      let : Module.Free R9 (0 : ModuleCat.{0} R9) := Module.Free.of_subsingleton R9 _
      infer_instance

private abbrev ternaryComplex :=
  (ChainComplex.TensorCoefficient.functor R9 originalComplex).obj ternary
private abbrev regularComplex :=
  (ChainComplex.TensorCoefficient.functor R9 originalComplex).obj regular

private theorem three_smul_ternary (m : ZMod 3) : (3 : R9) • m = 0 := by
  change reduction (3 : R9) * m = 0
  rw [show reduction (3 : R9) = 0 from quotient_three, zero_mul]

/-- Tensoring the differential with ZMod 3 gives the zero map. -/
private theorem ternaryComplex_d : ternaryComplex.d 1 0 = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro m a
  change R9 at a
  change (ternaryComplex.d 1 0).hom (m ⊗ₜ[R9] a) = 0
  have h := ChainComplex.TensorCoefficient.differential_tmul R9 originalComplex ternary 1 0 m a
  have hd : (originalComplex.d 1 0).hom a = (3 : R9) * a := by
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom originalComplex_d) a
  have hz : (m ⊗ₜ[R9] ((3 : R9) * a)) = 0 := by
    apply (TensorProduct.rid R9 (ZMod 3)).injective
    change ((3 : R9) * a) • m = 0
    rw [mul_smul, three_smul_ternary]
  exact h.trans ((congrArg (fun a : R9 => m ⊗ₜ[R9] a) hd).trans hz)

/-- The tensor of one with one in the quotient-coefficient degree-zero term is nonzero. -/
private theorem ternaryUnit_ne_zero : ((1 : ZMod 3) ⊗ₜ[R9] (1 : R9)) ≠ 0 := by
  intro h
  have h' := congrArg (TensorProduct.rid R9 (ZMod 3)) h
  have hone : (1 : ZMod 3) = 0 := by
    simpa only [TensorProduct.rid_tmul, one_smul, map_zero] using h'
  exact one_ne_zero hone

/-- The tensor of one with one is a degree-one quotient-coefficient cycle. -/
private def quotientCycleMap : regular ⟶ ternaryComplex.cycles 1 :=
  ternaryComplex.liftCycles
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R9 _ ((1 : ZMod 3) ⊗ₜ[R9] (1 : R9))))
    0 ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
      (by rw [ternaryComplex_d]; exact comp_zero)

private def quotientClassMap : regular ⟶ ternaryComplex.homology 1 :=
  quotientCycleMap ≫ ternaryComplex.homologyπ 1

private def quotientClass : ternaryComplex.homology 1 := quotientClassMap.hom 1

/-- The target class is the degree-zero homology class of the tensor of one with one. -/
private def targetClassMap : regular ⟶ ternaryComplex.homology 0 :=
  ModuleCat.ofHom
      (LinearMap.toSpanSingleton R9 _ ((1 : ZMod 3) ⊗ₜ[R9] (1 : R9))) ≫
    ChainComplex.homologyZeroClass ternaryComplex

private def targetClass : ternaryComplex.homology 0 := targetClassMap.hom 1

/-- Tensor-unit evaluation identifies the degree-zero coefficient term with ZMod 3. -/
private def unitEvaluation : ternaryComplex.X 0 ⟶ ternary := by
  let L : ternaryComplex.X 0 →ₗ[R9] ternary :=
    { toFun := fun x => TensorProduct.rid R9 (ZMod 3) x
      map_add' := fun x y => (TensorProduct.rid R9 (ZMod 3)).map_add x y
      map_smul' := fun r x => (TensorProduct.rid R9 (ZMod 3)).map_smul r x }
  exact ModuleCat.ofHom L

/-- On a pure tensor, evaluation multiplies its two residue coefficients. -/
private theorem unitEvaluation_tmul (m : ZMod 3) (a : R9) :
    unitEvaluation.hom (m ⊗ₜ[R9] a) = a • m :=
  TensorProduct.rid_tmul (R := R9) m a

/-- Evaluation descends to degree-zero homology since the coefficient differential is zero. -/
private def targetDetector : ternaryComplex.homology 0 ⟶ ternary :=
  (ChainComplex.homologyZeroIsoCokernel ternaryComplex).hom ≫
    cokernel.desc (ternaryComplex.d 1 0) unitEvaluation
      (by rw [ternaryComplex_d]; exact zero_comp)

private theorem targetDetector_class :
    ChainComplex.homologyZeroClass ternaryComplex ≫ targetDetector =
      unitEvaluation := by
  rw [targetDetector, ← Category.assoc,
    ChainComplex.homologyZeroIsoCokernel_class, cokernel.π_desc]

/-- The homology detector sends the target class to one modulo three. -/
private theorem targetClass_detection : targetDetector.hom targetClass = 1 := by
  let u : ternaryComplex.X 0 := (1 : ZMod 3) ⊗ₜ[R9] (1 : R9)
  have hclass : targetClass = (ChainComplex.homologyZeroClass ternaryComplex).hom u := by
    change (ChainComplex.homologyZeroClass ternaryComplex).hom
      ((LinearMap.toSpanSingleton R9 (ternaryComplex.X 0) u) (1 : R9)) = _
    exact congrArg (ChainComplex.homologyZeroClass ternaryComplex).hom
      (LinearMap.toSpanSingleton_apply_one _ _ _)
  have h := congrArg (fun f : ternaryComplex.X 0 ⟶ ternary => f.hom u) targetDetector_class
  have hu : unitEvaluation.hom u = (1 : ZMod 3) :=
    (unitEvaluation_tmul 1 1).trans (one_smul R9 (1 : ZMod 3))
  exact (congrArg targetDetector.hom hclass).trans (h.trans hu)

private theorem targetClass_ne_zero : targetClass ≠ 0 := by
  intro h
  have h1 := targetClass_detection
  rw [h, map_zero] at h1
  exact zero_ne_one h1

private theorem zeroCycle_class (x : regular ⟶ ternaryComplex.X 0)
    (hx : x ≫ ternaryComplex.d 0 ((ComplexShape.down ℕ).next 0) = 0) :
    ternaryComplex.liftCycles x ((ComplexShape.down ℕ).next 0) rfl hx ≫
        ternaryComplex.homologyπ 0 =
      x ≫ ChainComplex.homologyZeroClass ternaryComplex := by
  apply (cancel_mono ternaryComplex.isoHomologyι₀.hom).1
  change (ternaryComplex.liftCycles x _ rfl hx ≫ ternaryComplex.homologyπ 0) ≫
      ternaryComplex.homologyι 0 =
    (x ≫ ChainComplex.homologyZeroClass ternaryComplex) ≫ ternaryComplex.isoHomologyι₀.hom
  simp only [ChainComplex.homologyZeroClass, Category.assoc,
    HomologicalComplex.homology_π_ι, HomologicalComplex.liftCycles_i_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The connecting map is computed by lifting the quotient cycle to one modulo nine. -/
private theorem connecting_classMap :
    quotientClassMap ≫
        ChainComplex.TensorCoefficient.connecting R9 originalComplex
          originalComplex_terms_flat sequence sequence_shortExact 0 =
      targetClassMap := by
  let x₃ : regular ⟶ ternaryComplex.X 1 := ModuleCat.ofHom
    (LinearMap.toSpanSingleton R9 _ ((1 : ZMod 3) ⊗ₜ[R9] (1 : R9)))
  let x₂ : regular ⟶ regularComplex.X 1 := ModuleCat.ofHom
    (LinearMap.toSpanSingleton R9 _ ((1 : R9) ⊗ₜ[R9] (1 : R9)))
  let x₁ : regular ⟶ ternaryComplex.X 0 := ModuleCat.ofHom
    (LinearMap.toSpanSingleton R9 _ ((1 : ZMod 3) ⊗ₜ[R9] (1 : R9)))
  have hx₂ : x₂ ≫ ((ChainComplex.TensorCoefficient.functor R9 originalComplex).map
      quotient).f 1 = x₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    let F :=
      ((ChainComplex.TensorCoefficient.functor R9 originalComplex).map quotient).f 1
    let u : regularComplex.X 1 := (1 : R9) ⊗ₜ[R9] (1 : R9)
    let v : ternaryComplex.X 1 := (1 : ZMod 3) ⊗ₜ[R9] (1 : R9)
    change F.hom (r • u) = r • v
    have hu : F.hom u = v :=
      (ChainComplex.TensorCoefficient.map_tmul R9 originalComplex quotient 1
        (1 : R9) (show originalComplex.X 1 from (1 : R9))).trans
        (congrArg (fun a : ZMod 3 => a ⊗ₜ[R9] (1 : R9)) quotient_one)
    exact (F.hom.map_smul r u).trans (congrArg (fun z => r • z) hu)
  have hx₁ : x₁ ≫ ((ChainComplex.TensorCoefficient.functor R9 originalComplex).map
      inclusion).f 0 = x₂ ≫ regularComplex.d 1 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    let F := ((ChainComplex.TensorCoefficient.functor R9 originalComplex).map inclusion).f 0
    let d := regularComplex.d 1 0
    let u : ternaryComplex.X 0 := (1 : ZMod 3) ⊗ₜ[R9] (1 : R9)
    let v : regularComplex.X 1 := (1 : R9) ⊗ₜ[R9] (1 : R9)
    change F.hom (r • u) = d.hom (r • v)
    have hF : F.hom u = (3 : R9) ⊗ₜ[R9] (1 : R9) :=
      (ChainComplex.TensorCoefficient.map_tmul R9 originalComplex inclusion 0
        (1 : ZMod 3) (show originalComplex.X 0 from (1 : R9))).trans
        (congrArg (fun a : R9 => a ⊗ₜ[R9] (1 : R9)) inclusion_one)
    have hD : d.hom v = (1 : R9) ⊗ₜ[R9] (3 : R9) := by
      have h := ChainComplex.TensorCoefficient.differential_tmul R9 originalComplex regular 1 0
        (1 : R9) (show originalComplex.X 1 from (1 : R9))
      have hvalue : (originalComplex.d 1 0).hom
        (show originalComplex.X 1 from (1 : R9)) =
          (show originalComplex.X 0 from (3 : R9)) := by
        have hd := congrArg (fun f : regular ⟶ regular => f.hom (1 : R9)) originalComplex_d
        exact hd.trans (mul_one (3 : R9))
      exact h.trans (congrArg (fun a : R9 => (1 : R9) ⊗ₜ[R9] a) hvalue)
    have hTensor : (3 : R9) ⊗ₜ[R9] (1 : R9) = (1 : R9) ⊗ₜ[R9] (3 : R9) := by
      apply (TensorProduct.rid R9 R9).injective
      simp only [TensorProduct.rid_tmul, smul_eq_mul, mul_one, one_mul]
    have hu : F.hom u = d.hom v := hF.trans (hTensor.trans hD.symm)
    exact (F.hom.map_smul r u).trans
      ((congrArg (fun z => r • z) hu).trans (d.hom.map_smul r v).symm)
  have h := ChainComplex.TensorCoefficient.connecting_eq R9 originalComplex
    originalComplex_terms_flat sequence sequence_shortExact 0
    x₃ (by change x₃ ≫ ternaryComplex.d 1 0 = 0; rw [ternaryComplex_d]; exact comp_zero)
    x₂ hx₂ x₁ hx₁
  exact h.trans (zeroCycle_class x₁ _)

private abbrev δ := ChainComplex.TensorCoefficient.connecting R9 originalComplex
  originalComplex_terms_flat sequence sequence_shortExact 0

private theorem connecting_quotientClass : δ.hom quotientClass = targetClass := by
  exact congrArg (fun f : regular ⟶ ternaryComplex.homology 0 => f.hom (1 : R9))
    connecting_classMap

private theorem middleUnit_boundary :
    (regularComplex.d 1 0).hom ((1 : R9) ⊗ₜ[R9] (1 : R9)) =
      (3 : R9) ⊗ₜ[R9] (1 : R9) := by
  have h := ChainComplex.TensorCoefficient.differential_tmul R9 originalComplex regular 1 0
    (1 : R9) (show originalComplex.X 1 from (1 : R9))
  have hd : (originalComplex.d 1 0).hom (show originalComplex.X 1 from (1 : R9)) =
      (show originalComplex.X 0 from (3 : R9)) := by
    have hvalue := congrArg (fun f : regular ⟶ regular => f.hom (1 : R9)) originalComplex_d
    exact hvalue.trans (mul_one (3 : R9))
  have heq : (1 : R9) ⊗ₜ[R9] (3 : R9) = (3 : R9) ⊗ₜ[R9] (1 : R9) := by
    apply (TensorProduct.rid R9 R9).injective
    simp only [TensorProduct.rid_tmul, smul_eq_mul, mul_one, one_mul]
  exact h.trans ((congrArg (fun a : R9 => (1 : R9) ⊗ₜ[R9] a) hd).trans heq)

private theorem boundary_ne_zero : ((3 : R9) ⊗ₜ[R9] (1 : R9)) ≠ 0 := by
  intro hz
  have h := congrArg (TensorProduct.rid R9 R9) hz
  have h3 : (3 : R9) = 0 := by
    simpa only [TensorProduct.rid_tmul, smul_eq_mul, one_mul, map_zero] using h
  exact (by decide : (3 : R9) ≠ 0) h3

private theorem connecting_detection : targetDetector.hom (δ.hom quotientClass) = 1 :=
  (congrArg targetDetector.hom connecting_quotientClass).trans targetClass_detection

private theorem negative_connecting_detection :
    targetDetector.hom (-(δ.hom quotientClass)) = 2 := by
  let d₀ : ternaryComplex.homology 1 ⟶ ternaryComplex.homology 0 := δ
  let x₀ : ternaryComplex.homology 0 := d₀.hom quotientClass
  change targetDetector.hom (-x₀) = 2
  have hx : targetDetector.hom x₀ = 1 := connecting_detection
  exact (targetDetector.hom.map_neg x₀).trans
    ((congrArg Neg.neg hx).trans (by decide : -(1 : ZMod 3) = 2))

private theorem quotientClass_ne_zero : quotientClass ≠ 0 := by
  intro hz
  have hzero : δ.hom quotientClass = 0 := (congrArg δ.hom hz).trans δ.hom.map_zero
  exact targetClass_ne_zero (connecting_quotientClass.symm.trans hzero)

-- Exactness and the three distinct coefficient coordinates are earned from the residue maps.
example : sequence.ShortExact := sequence_shortExact

example : inclusion.hom (1 : ZMod 3) = 3 ∧ inclusion.hom (2 : ZMod 3) = 6 ∧
    quotient.hom (1 : R9) = 1 := ⟨inclusion_one, inclusion_two, quotient_one⟩

-- The endpoint differential vanishes, but the middle lift has the nonzero boundary three.
example : ternaryComplex.d 1 0 = 0 := ternaryComplex_d

example : (regularComplex.d 1 0).hom ((1 : R9) ⊗ₜ[R9] (1 : R9)) =
    (3 : R9) ⊗ₜ[R9] (1 : R9) ∧ ((3 : R9) ⊗ₜ[R9] (1 : R9)) ≠ 0 :=
  ⟨middleUnit_boundary, boundary_ne_zero⟩

-- Both classes were formed from unit tensors before the public connecting comparison.
example : ((1 : ZMod 3) ⊗ₜ[R9] (1 : R9)) ≠ 0 ∧
    quotientClass ≠ 0 ∧ targetClass ≠ 0 :=
  ⟨ternaryUnit_ne_zero, quotientClass_ne_zero, targetClass_ne_zero⟩

example : δ.hom quotientClass = targetClass := connecting_quotientClass

example : targetDetector.hom (δ.hom quotientClass) = 1 := connecting_detection

example : targetDetector.hom (-(δ.hom quotientClass)) = 2 := negative_connecting_detection

-- These two residues differ, so the test detects a reversal of the actual connecting sign.
example : δ.hom quotientClass ≠ -(δ.hom quotientClass) := by
  intro h
  have hd := congrArg targetDetector.hom h
  have h12 : (1 : ZMod 3) = 2 :=
    connecting_detection.symm.trans (hd.trans negative_connecting_detection)
  exact (by decide : (1 : ZMod 3) ≠ 2) h12

end MathlibExtTest.TensorCoefficientOddPrime

end
