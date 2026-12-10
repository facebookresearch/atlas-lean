/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroundDerivedExtTorDuality
public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.GroundAlgebraRestrictionDuality
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ResolutionHomotopy
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.UniversalEnveloping.ProjectiveResolution
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Tactic.NormNum

/-!
# A nonflat coefficient extension in arbitrary-left-module duality

The Lie algebra is the first-projection integer module over `ℤ × ℤ`.
Its displayed retract makes it projective; the second idempotent proves
it is not free. Augmentation gives the actual enveloping actions on
`ZMod9` and `ZMod3`. The kernel of their reduction map is the original
three-torsion submodule inside `ZMod9`, not a replacement coefficient.

That kernel is ground-nonflat. Its nonsplit coefficient sequence has an
exact reversed Hom sequence into the native enough-injectives target.
The actual injective extension takes three in `ZMod9` to the nonzero
image of the kernel's three. The ground tensor–Hom counit independently
detects a nonzero native Tor0 class, which is killed by three.

The arbitrary left module used by duality is the actual Hom coefficient
module. The native derived Ext0 identity class is independently nonzero.
Its three native dual images agree and are nonzero; target multiplication
by three kills their functional. No comparison-value hypothesis is used.
The displayed Tor reader is independent of those Ext comparisons.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits ChevalleyEilenberg Opposite MulOpposite
open scoped TensorProduct ModuleCat.Algebra

namespace MathlibExtTest.NonflatGroundResolutionDuality

private abbrev R := ℤ × ℤ
private instance : Algebra R ℤ := (RingHom.fst ℤ ℤ).toAlgebra
private instance : LieRing ℤ := LieRing.ofAssociativeRing
private instance : LieAlgebra R ℤ := LieAlgebra.ofAssociativeAlgebra
private def inclusion : ℤ →ₗ[R] R where
  toFun z := (z, 0)
  map_add' _ _ := rfl
  map_smul' r z := by change (r.1 * z, 0) = (r.1 * z, r.2 * 0); simp
private def projection : R →ₗ[R] ℤ where
  toFun r := r.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private instance : Module.Projective R ℤ :=
  Module.Projective.of_split inclusion projection (by ext z; rfl)
private lemma lie_notFree : ¬ Module.Free R ℤ := by
  intro h
  letI : Module.Free R ℤ := h
  have h0 : ((0, 1) : R) = 0 := eq_of_smul_eq_smul (α := ℤ) (fun z => by
    change (0 : ℤ) * z = 0 * z
    rfl)
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg Prod.snd h0)

private abbrev U := UniversalEnvelopingAlgebra R ℤ
private def coefficientRing (n : ℕ) : R →+* ZMod n :=
  (Int.castRingHom (ZMod n)).comp (RingHom.fst ℤ ℤ)
private def coefficientEnveloping (n : ℕ) : U →+* ZMod n :=
  (coefficientRing n).comp (UniversalEnvelopingAlgebra.augmentation R ℤ).toRingHom
private def coefficientOpposite (n : ℕ) : Uᵐᵒᵖ →+* ZMod n where
  toFun a := coefficientEnveloping n (unop a)
  map_zero' := (coefficientEnveloping n).map_zero
  map_one' := (coefficientEnveloping n).map_one
  map_add' a b := (coefficientEnveloping n).map_add (unop a) (unop b)
  map_mul' a b := by
    change coefficientEnveloping n (unop b * unop a) =
      coefficientEnveloping n (unop a) * coefficientEnveloping n (unop b)
    rw [map_mul, mul_comm]
private instance coefficientModule (n : ℕ) : Module Uᵐᵒᵖ (ZMod n) :=
  Module.compHom (ZMod n) (coefficientOpposite n)
private abbrev N9 : ModuleCat.{0} Uᵐᵒᵖ := ModuleCat.of Uᵐᵒᵖ (ZMod 9)
private abbrev N3 : ModuleCat.{0} Uᵐᵒᵖ := ModuleCat.of Uᵐᵒᵖ (ZMod 3)
private def reductionRing : ZMod 9 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)
private lemma reduction_coefficient (a : Uᵐᵒᵖ) :
    reductionRing (coefficientOpposite 9 a) = coefficientOpposite 3 a := by
  change reductionRing (((UniversalEnvelopingAlgebra.augmentation R ℤ) (unop a)).1 : ZMod 9) =
    (((UniversalEnvelopingAlgebra.augmentation R ℤ) (unop a)).1 : ZMod 3)
  exact reductionRing.map_intCast _
private def reduction : N9 ⟶ N3 := ModuleCat.ofHom
  { toFun := reductionRing
    map_add' := reductionRing.map_add
    map_smul' a x := by
      change reductionRing (coefficientOpposite 9 a * x) =
        coefficientOpposite 3 a * reductionRing x
      rw [map_mul, reduction_coefficient] }
private lemma reduction_surjective : Function.Surjective reduction :=
  ZMod.castHom_surjective (by decide : 3 ∣ 9)
private abbrev K : ModuleCat.{0} Uᵐᵒᵖ := ModuleCat.of Uᵐᵒᵖ (LinearMap.ker reduction.hom)
private def kernelInclusion : K ⟶ N9 := ModuleCat.ofHom (LinearMap.ker reduction.hom).subtype
private instance : Mono kernelInclusion :=
  (ModuleCat.mono_iff_injective _).2 (LinearMap.ker reduction.hom).injective_subtype
private def coefficientSequence : ShortComplex (ModuleCat.{0} Uᵐᵒᵖ) :=
  reduction.hom.shortComplexKer
private lemma coefficientSequence_shortExact : coefficientSequence.ShortExact :=
  LinearMap.shortExact_shortComplexKer reduction_surjective

private def three : K := ⟨(3 : ZMod 9), by change reductionRing 3 = 0; norm_num⟩
private lemma three_nonzero : three ≠ 0 := by
  intro h
  have h' := congrArg (fun x : K => (x.val : ZMod 9)) h
  exact (by decide : (3 : ZMod 9) ≠ 0) h'
private lemma ground_smul (n : ℕ) (r : R) (x : ModuleCat.of Uᵐᵒᵖ (ZMod n)) :
    r • x = coefficientRing n r * x := by
  change coefficientEnveloping n (algebraMap R U r) * x = coefficientRing n r * x
  have hr : UniversalEnvelopingAlgebra.augmentation R ℤ (algebraMap R U r) = r := by
    simpa using (UniversalEnvelopingAlgebra.augmentation R ℤ).commutes r
  rw [coefficientEnveloping, RingHom.comp_apply, hr]
private lemma triple_kernel (x : K) : (3 : R) • x = 0 := by
  apply Subtype.ext
  change (3 : R) • (x.val : N9) = 0
  rw [ground_smul]
  change (3 : ZMod 9) * x.val = 0
  exact (show ∀ y : ZMod 9, reductionRing y = 0 → (3 : ZMod 9) * y = 0 from by decide)
    x.val x.property
private lemma coefficientSequence_not_split : ¬ ∃ s : N3 ⟶ N9, s ≫ reduction = 𝟙 N3 := by
  rintro ⟨s, hs⟩
  have hred : reductionRing (s.hom (1 : N3)) = 1 :=
    congrArg (fun f : N3 ⟶ N3 => f.hom (1 : N3)) hs
  have htriple : (3 : R) • s.hom (1 : N3) = 0 := by
    let s₀ := (ModuleCat.restrictScalars (algebraMap R Uᵐᵒᵖ)).map s
    change (3 : R) • s₀.hom (1 : N3) = 0
    rw [← s₀.hom.map_smul, ground_smul]
    change s₀.hom ((3 : ZMod 3) * 1) = 0
    norm_num
  rw [ground_smul] at htriple
  change (3 : ZMod 9) * s.hom (1 : N3) = 0 at htriple
  exact (show ∀ y : ZMod 9, (3 : ZMod 9) * y = 0 → reductionRing y ≠ 1 from by decide)
    (s.hom 1) htriple hred

private abbrev KR : ModuleCat.{0} R :=
  (ModuleCat.restrictScalars (algebraMap R Uᵐᵒᵖ)).obj K
private def tripleGround : R →ₗ[R] R := (3 : R) • LinearMap.id
private lemma tripleGround_injective : Function.Injective tripleGround := by
  intro x y h
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    change (3 : ℤ) * x.1 = 3 * y.1 at hx
    exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) hx
  · have hx := congrArg Prod.snd h
    change (3 : ℤ) * x.2 = 3 * y.2 at hx
    exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) hx
private def groundTensor : R ⊗[R] KR := (1 : R) ⊗ₜ[R] three
private lemma groundTensor_nonzero : groundTensor ≠ 0 := by
  intro h
  have hv := congrArg (TensorProduct.lid R KR) h
  rw [map_zero] at hv
  change (TensorProduct.lid R KR) ((1 : R) ⊗ₜ[R] three) = 0 at hv
  rw [TensorProduct.lid_tmul, one_smul] at hv
  exact three_nonzero hv
private lemma groundTensor_triple : tripleGround.rTensor KR groundTensor = 0 := by
  change TensorProduct.map tripleGround LinearMap.id ((1 : R) ⊗ₜ[R] three) = 0
  rw [TensorProduct.map_tmul]
  change ((3 : R) • (1 : R)) ⊗ₜ[R] three = 0
  rw [TensorProduct.smul_tmul', triple_kernel, TensorProduct.tmul_zero]
private lemma kernel_notFlat : ¬ Module.Flat R KR := by
  intro h
  letI : Module.Flat R KR := h
  have hi := Module.Flat.rTensor_preserves_injective_linearMap tripleGround tripleGround_injective
  exact groundTensor_nonzero (hi (groundTensor_triple.trans (tripleGround.rTensor KR).map_zero.symm))

private abbrev I : ModuleCat.{0} R := Injective.under KR
private def j : KR ⟶ I := Injective.ι KR
private instance : Injective I := inferInstance
private instance : Mono j := inferInstance
private abbrev X : ModuleCat.{0} U := ModuleCat.BalancedTensor.rightCoefficientHom R U K I
private def jElement : X := j.hom
private lemma j_three_nonzero : j.hom three ≠ 0 := by
  intro h
  have hj := (ModuleCat.mono_iff_injective j).1 inferInstance
  exact three_nonzero (hj (h.trans j.hom.map_zero.symm))
private def extendedFunctional : ModuleCat.BalancedTensor.rightCoefficientHom R U N9 I :=
  ModuleCat.BalancedTensor.rightCoefficientHomExtend R U I kernelInclusion jElement
private lemma extendedFunctional_three : extendedFunctional (3 : N9) = j.hom three := by
  have h := ModuleCat.BalancedTensor.rightCoefficientHomPrecomp_extend
    R U I kernelInclusion jElement
  exact LinearMap.congr_fun h three
private lemma extendedFunctional_three_nonzero : extendedFunctional (3 : N9) ≠ 0 := by
  rw [extendedFunctional_three]
  exact j_three_nonzero
private lemma dualSequence_shortExact :
    (coefficientSequence.op.map (ModuleCat.BalancedTensor.rightCoefficientHomFunctor R U I)).ShortExact :=
  ModuleCat.BalancedTensor.rightCoefficientHom_map_shortExact R U I coefficientSequence
    coefficientSequence_shortExact

private instance tensor_additive :
    (ModuleCat.BalancedTensor.functor R U K : ModuleCat.{0} U ⥤ ModuleCat.{0} R).Additive :=
  ModuleCat.BalancedTensor.additive R U K
private def tensorPair : (ModuleCat.BalancedTensor.functor R U K).obj X :=
  TensorProduct.Balanced.mk R U K X three jElement
private def counit : (ModuleCat.BalancedTensor.functor R U K).obj X ⟶ I :=
  (ModuleCat.BalancedTensor.groundTensorHomAdjunction R U K).counit.app I
private lemma counit_tensorPair : counit.hom tensorPair = j.hom three :=
  ModuleCat.BalancedTensor.groundTensorHomAdjunction_counit_mk R U K I three jElement
private lemma tensorPair_nonzero : tensorPair ≠ 0 := by
  intro h
  have hv := counit_tensorPair
  rw [h, counit.hom.map_zero] at hv
  exact j_three_nonzero hv.symm
private lemma tensorPair_triple : (3 : R) • tensorPair = 0 := by
  have h := LinearMap.congr_fun ((TensorProduct.Balanced.mk R U K X).map_smul (3 : R) three) jElement
  rw [triple_kernel, map_zero, LinearMap.zero_apply] at h
  exact h.symm
private def torZeroIso :=
  (ModuleCat.BalancedTensor.functor R U K : ModuleCat.{0} U ⥤ ModuleCat.{0} R).leftDerivedZeroIsoSelf
private def torPair : ((ModuleCat.BalancedTensor.functor R U K).leftDerived 0).obj X :=
  (torZeroIso.inv.app X).hom tensorPair
private def torReader : ((ModuleCat.BalancedTensor.functor R U K).leftDerived 0).obj X →ₗ[R] I :=
  counit.hom.comp (torZeroIso.hom.app X).hom
private lemma torReader_pair : torReader torPair = j.hom three := by
  have h := congrArg (fun f => counit.hom (f.hom tensorPair))
    (NatTrans.congr_app torZeroIso.inv_hom_id X)
  simpa [torReader, torPair, ModuleCat.comp_apply] using h.trans counit_tensorPair
private lemma torPair_nonzero : torPair ≠ 0 := by
  intro h
  have hv := torReader_pair
  rw [h, torReader.map_zero] at hv
  exact j_three_nonzero hv.symm
private lemma torPair_triple : (3 : R) • torPair = 0 := by
  rw [torPair, ← (torZeroIso.inv.app X).hom.map_smul, tensorPair_triple,
    (torZeroIso.inv.app X).hom.map_zero]

private lemma identity_nonzero : (𝟙 X : X ⟶ X) ≠ 0 := by
  intro h
  have hv := congrArg (fun f : X ⟶ X => f.hom jElement three) h
  exact j_three_nonzero hv
private def alpha : Abelian.Ext X X 0 := Abelian.Ext.mk₀ (𝟙 X)
private lemma alpha_nonzero : alpha ≠ 0 := by
  intro h
  exact identity_nonzero ((Abelian.Ext.mk₀_eq_zero_iff (𝟙 X)).1 h)
private def derivedIso := ModuleCat.BalancedTensor.groundDerivedExtIsoTorHom R U K I X 0
private def phi := derivedIso.hom.hom alpha
private lemma phi_nonzero : phi ≠ 0 := by
  intro h
  let e := derivedIso.toLinearEquiv
  exact alpha_nonzero (e.injective (h.trans e.map_zero.symm))
private def firstAlpha := (Abelian.firstVariableLinearExtIso R X 0).inv.app X alpha
private def firstPhi := ((ModuleCat.BalancedTensor.groundExtTorHomNatIso R U K I 0).hom.app (op X)).hom firstAlpha
private lemma firstPhi_eq : firstPhi = phi := rfl
private def rightAlpha :=
  (Abelian.rightDerivedLinearCoyonedaIsoFirstVariableExt R X 0).inv.app X firstAlpha
private def rightPhi :=
  (ModuleCat.BalancedTensor.groundRightDerivedIsoTorHom R U K I X 0).hom.hom rightAlpha
private lemma rightPhi_eq : rightPhi = phi := by
  let e := (Abelian.rightDerivedLinearCoyonedaIsoFirstVariableExt R X 0).app X
  have h := congrArg (fun f =>
    ((ModuleCat.BalancedTensor.groundExtTorHomNatIso R U K I 0).hom.app (op X)).hom
      (f.hom firstAlpha)) e.inv_hom_id
  exact h.trans firstPhi_eq

private def targetTriple : I ⟶ I := (3 : R) • 𝟙 I
private lemma homTargetTriple_zero :
    ModuleCat.BalancedTensor.rightCoefficientHomPostcomp R U K targetTriple = (0 : X ⟶ X) := by
  apply ModuleCat.hom_ext
  ext f n
  rw [ModuleCat.BalancedTensor.rightCoefficientHomPostcomp_apply]
  change (3 : R) • f n = 0
  rw [← f.map_smul, triple_kernel, f.map_zero]
private lemma phi_targetTriple_zero :
    (ModuleCat.BalancedTensor.groundTorHomTargetMap R U I K targetTriple X 0).hom phi = 0 := by
  have h := ModuleCat.BalancedTensor.groundDerivedExtIsoTorHom_naturality_target
    R U K I X targetTriple 0
  have hv := congrArg (fun f => f.hom alpha) h
  rw [homTargetTriple_zero, Functor.map_zero, zero_comp] at hv
  exact hv.symm

private abbrev CE := liftedEnvelopingProjectiveResolutionOfProjective.{0, 0, 0} R ℤ
private abbrev Canonical := projectiveResolution (liftedEnvelopingTrivial.{0, 0, 0} R ℤ)
private lemma actualCETensorResolution_coherence :
    ((ModuleCat.BalancedTensor.functor R U K).mapHomotopyEquiv
      (ProjectiveResolution.homotopyEquiv CE Canonical)).toHomologyIso 1 =
      (CE.isoLeftDerivedObj (ModuleCat.BalancedTensor.functor R U K) 1).symm ≪≫
        Canonical.isoLeftDerivedObj (ModuleCat.BalancedTensor.functor R U K) 1 :=
  Functor.imageResolutionHomotopyIso_eq (ModuleCat.BalancedTensor.functor R U K) CE Canonical 1

private def groundOppositeMap : Rᵐᵒᵖ →+* R where
  toFun := unop
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' a b := by change unop b * unop a = unop a * unop b; exact mul_comm _ _
private instance : Module Rᵐᵒᵖ R := Module.compHom R groundOppositeMap
private abbrev GroundRight : ModuleCat.{0} Rᵐᵒᵖ := ModuleCat.of Rᵐᵒᵖ R
private def groundFunctional : ModuleCat.BalancedTensor.rightCoefficientHom R R GroundRight I :=
  { toFun := fun r => r • j.hom three
    map_add' r s := add_smul r s _
    map_smul' r s := mul_smul r s _ }
private def restrictionIso := ModuleCat.BalancedTensor.rightCoefficientHomAlgebraRestrictionIso
  R (UniversalEnvelopingAlgebra.augmentation R ℤ) GroundRight I
private lemma restrictionIso_value : restrictionIso.hom.hom groundFunctional (1 : GroundRight) = j.hom three := by
  rw [ModuleCat.BalancedTensor.rightCoefficientHomAlgebraRestrictionIso_hom_apply]
  exact one_smul R _
private lemma restrictionIso_generator_zero (x : ℤ) :
    UniversalEnvelopingAlgebra.ι R x • restrictionIso.hom.hom groundFunctional = 0 := by
  rw [← restrictionIso.hom.hom.map_smul]
  change restrictionIso.hom.hom
    ((UniversalEnvelopingAlgebra.augmentation R ℤ (UniversalEnvelopingAlgebra.ι R x)) • groundFunctional) = 0
  rw [UniversalEnvelopingAlgebra.augmentation_ι, zero_smul, restrictionIso.hom.hom.map_zero]

example : ¬ Module.Free R ℤ := lie_notFree
example : coefficientSequence.ShortExact := coefficientSequence_shortExact
example : ¬ ∃ s : N3 ⟶ N9, s ≫ reduction = 𝟙 N3 := coefficientSequence_not_split
example : three ≠ 0 := three_nonzero
example : ¬ Module.Flat R KR := kernel_notFlat
example :
    (coefficientSequence.op.map (ModuleCat.BalancedTensor.rightCoefficientHomFunctor R U I)).ShortExact :=
  dualSequence_shortExact
example : Function.Surjective (ModuleCat.BalancedTensor.rightCoefficientHomPrecomp R U kernelInclusion I) :=
  ModuleCat.BalancedTensor.rightCoefficientHomPrecomp_surjective R U I kernelInclusion
example : extendedFunctional (3 : N9) = j.hom three := extendedFunctional_three
example : extendedFunctional (3 : N9) ≠ 0 := extendedFunctional_three_nonzero
example : counit.hom tensorPair = j.hom three := counit_tensorPair
example : tensorPair ≠ 0 := tensorPair_nonzero
example : torPair ≠ 0 := torPair_nonzero
example : torReader torPair = j.hom three := torReader_pair
example : (3 : R) • torPair = 0 := torPair_triple
example : alpha ≠ 0 := alpha_nonzero
example : phi ≠ 0 := phi_nonzero
example : firstPhi = phi := firstPhi_eq
example : rightPhi = phi := rightPhi_eq
example : firstPhi ≠ 0 := by rw [firstPhi_eq]; exact phi_nonzero
example : rightPhi ≠ 0 := by rw [rightPhi_eq]; exact phi_nonzero
example : (ModuleCat.BalancedTensor.groundTorHomTargetMap R U I K targetTriple X 0).hom phi = 0 :=
  phi_targetTriple_zero
example :
    ((ModuleCat.BalancedTensor.functor R U K).mapHomotopyEquiv
      (ProjectiveResolution.homotopyEquiv CE Canonical)).toHomologyIso 1 =
      (CE.isoLeftDerivedObj (ModuleCat.BalancedTensor.functor R U K) 1).symm ≪≫
        Canonical.isoLeftDerivedObj (ModuleCat.BalancedTensor.functor R U K) 1 :=
  actualCETensorResolution_coherence
example :
    ((coefficientSequence.op.map (ModuleCat.BalancedTensor.rightCoefficientHomFunctor R U I)).map
      (ModuleCat.BalancedTensor.functor R U K)).Exact :=
  (ModuleCat.BalancedTensor.groundTensor_map_shortExact_right R U K _ dualSequence_shortExact).1
example : restrictionIso.hom.hom groundFunctional (1 : GroundRight) = j.hom three := restrictionIso_value
example : restrictionIso.hom.hom groundFunctional (1 : GroundRight) ≠ 0 := by
  rw [restrictionIso_value]
  exact j_three_nonzero
example (x : ℤ) : UniversalEnvelopingAlgebra.ι R x • restrictionIso.hom.hom groundFunctional = 0 :=
  restrictionIso_generator_zero x

end MathlibExtTest.NonflatGroundResolutionDuality
