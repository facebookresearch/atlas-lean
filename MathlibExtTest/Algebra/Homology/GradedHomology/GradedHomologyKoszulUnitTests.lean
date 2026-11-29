/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.GradedHomology.Koszul
public import MathlibExt.Algebra.Homology.HomologyCoalgebra.NativeUnitComparison
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Nonzero odd homology products, their Koszul sign, and scalar unit comparisons

Both chain factors are `ZMod 6` concentrated in degree one. Their classes are formed by
the native cycle projection. An independent degree-two coefficient map descends through
the actual homology cokernel and detects the canonical tensorator value as `1`.
Odd interchange gives `−1 = 5`. Actual coefficient maps multiply by two and then three,
so the nonzero product value `2` is killed. Tensor colimit preservation is earned from the
native closed tensor adjunction and its braided right-tensor counterpart.

The module category has object world one and morphism world zero. The scalar unit fixture
uses the native comparison's required common ring/module world zero, retaining its actual
`ULift` up/down maps. No tensorator isomorphism or Künneth conclusion is an input.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped TensorProduct

namespace MathlibExtTest.GradedHomologyKoszulUnit

private abbrev R := ZMod 6
private abbrev MC := ModuleCat.{0} R
private abbrev N := ModuleCat.of R R
private abbrev c := ComplexShape.down ℕ

private instance rightTensorFinite (M : MC) : PreservesFiniteColimits (tensorRight M) := by
  let adj := (ihom.adjunction M).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight M)
  let _ : PreservesColimits (tensorRight M) := adj.leftAdjoint_preservesColimits
  infer_instance

private abbrev K := (HomologicalComplex.single MC c 1).obj N
private abbrev T := K ⊗ K
private abbrev eX := singleObjXSelf c 1 N
private abbrev eH := singleObjHomologySelfIso c 1 N
private abbrev H := HomologicalComplex.GradedHomology.homologyFunctor.obj K

private def raw (a : R) : K.X 1 := eX.inv.hom a

private lemma raw_cycle (a : R) : (K.sc 1).g (raw a) = 0 := by
  change (K.d 1 (c.next 1)).hom (raw a) = 0
  simp only [HomologicalComplex.single_obj_d, ModuleCat.hom_zero, LinearMap.zero_apply]

private def cycle (a : R) : K.cycles 1 := (K.sc 1).cyclesMk (raw a) (raw_cycle a)

private def oddClass (a : R) : K.homology 1 := (K.homologyπ 1).hom (cycle a)

private lemma cycle_i (a : R) : (K.iCycles 1).hom (cycle a) = raw a :=
  ShortComplex.i_cyclesMk (K.sc 1) (raw a) (raw_cycle a)

private lemma class_value (a : R) : eH.hom.hom (oddClass a) = a := by
  have h : K.homologyπ 1 ≫ eH.hom = K.iCycles 1 ≫ eX.hom :=
    (homologyπ_singleObjHomologySelfIso_hom c 1 N).trans
      (singleObjCyclesSelfIso_hom c 1 N)
  have hp := ConcreteCategory.congr_hom h (cycle a)
  change eH.hom.hom (oddClass a) = eX.hom.hom ((K.iCycles 1).hom (cycle a)) at hp
  exact hp.trans ((congrArg eX.hom.hom (cycle_i a)).trans (ModuleCat.hom_inv_apply eX a))

example : oddClass (1 : R) ≠ 0 := by
  intro h
  have hv := class_value (1 : R)
  rw [h, map_zero] at hv
  exact zero_ne_one hv

private abbrev B := (((curriedTensor MC).mapBifunctorHomologicalComplex c c).obj K).obj K

private lemma tensor_d_zero (i j : ℕ) : T.d i j = 0 := by
  change (B.total c).d i j = 0
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  rw [Limits.comp_zero]
  change B.ιTotal c p q i h ≫ (B.D₁ c i j + B.D₂ c i j) = 0
  rw [Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
  have hd₁ : (B.d p (c.next p)).f q = 0 := by
    change ((curriedTensor MC).map (K.d p (c.next p))).app (K.X q) = 0
    rw [HomologicalComplex.single_obj_d, Functor.map_zero, zero_app]
  have hd₂ : (B.X p).d q (c.next q) = 0 := by
    change ((curriedTensor MC).obj (K.X p)).map (K.d q (c.next q)) = 0
    rw [HomologicalComplex.single_obj_d, Functor.map_zero]
  have h₁ : B.d₁ c p q j = 0 := by
    dsimp only [HomologicalComplex₂.d₁]
    rw [hd₁, Limits.zero_comp, smul_zero]
  have h₂ : B.d₂ c p q j = 0 := by
    dsimp only [HomologicalComplex₂.d₂]
    rw [hd₂, Limits.zero_comp, smul_zero]
  rw [h₁, h₂, zero_add]

private def coefficientAtTwo (p q : ℕ) (h : p + q = 2) : K.X p ⊗ K.X q ⟶ N := by
  if hp : p = 1 then
    have hq : q = 1 := by omega
    subst p q
    exact (eX.hom ⊗ₘ eX.hom) ≫ (λ_ N).hom
  else
    exact 0

private def termDetector : T.X 2 ⟶ N :=
  GradedObject.Monoidal.tensorObjDesc (coefficientAtTwo)

private lemma termDetector_ι : ιTensorObj K K 1 1 2 rfl ≫ termDetector =
    (eX.hom ⊗ₘ eX.hom) ≫ (λ_ N).hom := by
  change GradedObject.Monoidal.ιTensorObj K.X K.X 1 1 2 rfl ≫
    GradedObject.Monoidal.tensorObjDesc coefficientAtTwo = _
  rw [GradedObject.Monoidal.ι_tensorObjDesc]
  simp only [coefficientAtTwo, dif_pos rfl]

private lemma detector_boundary : T.toCycles 3 2 ≫ (T.iCycles 2 ≫ termDetector) = 0 := by
  rw [← Category.assoc, HomologicalComplex.toCycles_i, tensor_d_zero, Limits.zero_comp]

private def detector : T.homology 2 ⟶ N :=
  (T.homologyIsCokernel (i := 3) (j := 2) (ChainComplex.prev ℕ 2)).desc
    (CokernelCofork.ofπ (T.iCycles 2 ≫ termDetector) detector_boundary)

private lemma detector_π : T.homologyπ 2 ≫ detector = T.iCycles 2 ≫ termDetector :=
  (T.homologyIsCokernel (i := 3) (j := 2) (ChainComplex.prev ℕ 2)).fac
    (CokernelCofork.ofπ (T.iCycles 2 ≫ termDetector) detector_boundary) WalkingParallelPair.one

private def summand (a b : R) : (H ⊗ H) 2 :=
  (GradedObject.Monoidal.ιTensorObj H H 1 1 2 rfl).hom (oddClass a ⊗ₜ[R] oddClass b)

private def product (a b : R) : T.homology 2 :=
  (HomologicalComplex.GradedHomology.tensorator K K 2).hom (summand a b)

private lemma product_value (a b : R) : detector.hom (product a b) = a * b := by
  have hQ := HomologicalComplex.GradedHomology.quotient_tensorator K K 1 1 2 rfl
  have h : (K.homologyπ 1 ⊗ₘ K.homologyπ 1) ≫
      GradedObject.Monoidal.ιTensorObj H H 1 1 2 rfl ≫
        HomologicalComplex.GradedHomology.tensorator K K 2 ≫ detector =
      (K.iCycles 1 ⊗ₘ K.iCycles 1) ≫ (eX.hom ⊗ₘ eX.hom) ≫ (λ_ N).hom := by
    calc
      _ = HomologicalComplex.GradedHomology.cyclesPair K K 1 1 2 rfl ≫
          (T.homologyπ 2 ≫ detector) := by
        simpa only [Category.assoc] using congrArg (fun f => f ≫ detector) hQ
      _ = HomologicalComplex.GradedHomology.cyclesPair K K 1 1 2 rfl ≫
          (T.iCycles 2 ≫ termDetector) := by rw [detector_π]
      _ = (HomologicalComplex.GradedHomology.cyclesPair K K 1 1 2 rfl ≫
          T.iCycles 2) ≫ termDetector := by simp only [Category.assoc]
      _ = ((K.iCycles 1 ⊗ₘ K.iCycles 1) ≫ ιTensorObj K K 1 1 2 rfl) ≫
          termDetector := by rw [HomologicalComplex.GradedHomology.cyclesPair_i]
      _ = (K.iCycles 1 ⊗ₘ K.iCycles 1) ≫ (eX.hom ⊗ₘ eX.hom) ≫ (λ_ N).hom := by
        rw [Category.assoc, termDetector_ι]
  have hp := ConcreteCategory.congr_hom h (cycle a ⊗ₜ[R] cycle b)
  change detector.hom (product a b) = (λ_ N).hom.hom
    (eX.hom.hom ((K.iCycles 1).hom (cycle a)) ⊗ₜ[R]
      eX.hom.hom ((K.iCycles 1).hom (cycle b))) at hp
  rw [cycle_i, cycle_i] at hp
  have ha : eX.hom.hom (raw a) = a := ModuleCat.hom_inv_apply eX a
  have hb : eX.hom.hom (raw b) = b := ModuleCat.hom_inv_apply eX b
  rw [ha, hb] at hp
  exact hp.trans (ModuleCat.leftUnitor_hom_apply a b)

example : detector.hom (product (1 : R) (1 : R)) = (1 : R) := by
  exact (product_value 1 1).trans (mul_one 1)

example : product (1 : R) (1 : R) ≠ 0 := by
  intro h
  have hv := product_value (1 : R) (1 : R)
  rw [h, map_zero, mul_one] at hv
  exact zero_ne_one hv

private lemma odd_swap (a b : R) :
    (HomologicalComplex.GradedHomology.koszulSwapHom H H 2).hom (summand a b) =
      -summand b a := by
  have h := HomologicalComplex.GradedHomology.ι_koszulSwapHom H H 1 1 2 rfl
  simp only [HomologicalComplex.GradedHomology.sign, Nat.mul_one, pow_one,
    neg_one_zsmul] at h
  have hp := ConcreteCategory.congr_hom h (oddClass a ⊗ₜ[R] oddClass b)
  change (HomologicalComplex.GradedHomology.koszulSwapHom H H 2).hom (summand a b) =
    -(GradedObject.Monoidal.ιTensorObj H H 1 1 2 rfl).hom
      ((β_ (K.homology 1) (K.homology 1)).hom.hom (oddClass a ⊗ₜ[R] oddClass b)) at hp
  rw [ModuleCat.braiding_hom_apply] at hp
  exact hp

private def braidedProduct (a b : R) : T.homology 2 :=
  (HomologicalComplex.homologyMap (koszulTensorBraidingIso K K).hom 2).hom (product a b)

private lemma braided_product (a b : R) : braidedProduct a b = -product b a := by
  have h := congrArg (fun f : H ⊗ H ⟶
    HomologicalComplex.GradedHomology.homologyFunctor.obj T => f 2)
    (HomologicalComplex.GradedHomology.tensorator_braiding K K)
  have hp := ConcreteCategory.congr_hom h (summand a b)
  change braidedProduct a b =
    (HomologicalComplex.GradedHomology.tensorator K K 2).hom
      ((HomologicalComplex.GradedHomology.koszulSwapHom H H 2).hom (summand a b)) at hp
  rw [odd_swap, map_neg] at hp
  exact hp

example : detector.hom (braidedProduct (1 : R) (1 : R)) = (5 : R) := by
  rw [braided_product, map_neg, product_value]
  norm_num [R]

example : braidedProduct (1 : R) (1 : R) ≠ product (1 : R) (1 : R) := by
  intro h
  have hp := congrArg detector.hom h
  rw [braided_product, map_neg, product_value, product_value] at hp
  norm_num [R] at hp

private def scalarMap (r : R) : N ⟶ N := ModuleCat.ofHom ((LinearMap.lsmul R R) r)

private def coefficient (r : R) : K ⟶ K := (HomologicalComplex.single MC c 1).map (scalarMap r)

private lemma coefficient_class (r a : R) :
    (HomologicalComplex.homologyMap (coefficient r) 1).hom (oddClass a) = oddClass (r * a) := by
  apply (ModuleCat.mono_iff_injective eH.hom).mp inferInstance
  have h := singleObjHomologySelfIso_hom_naturality c 1 (scalarMap r)
  have hp := ConcreteCategory.congr_hom h (oddClass a)
  change eH.hom.hom ((HomologicalComplex.homologyMap (coefficient r) 1).hom (oddClass a)) =
    (scalarMap r).hom (eH.hom.hom (oddClass a)) at hp
  rw [class_value] at hp
  rw [class_value]
  exact hp

private lemma mapped_product (r s a b : R) :
    (HomologicalComplex.homologyMap (coefficient r ⊗ₘ coefficient s) 2).hom (product a b) =
      product (r * a) (s * b) := by
  let fr := HomologicalComplex.GradedHomology.homologyFunctor.map (coefficient r)
  let fs := HomologicalComplex.GradedHomology.homologyFunctor.map (coefficient s)
  have hNat : (fr ⊗ₘ fs) 2 ≫ HomologicalComplex.GradedHomology.tensorator K K 2 =
      HomologicalComplex.GradedHomology.tensorator K K 2 ≫
        HomologicalComplex.homologyMap (coefficient r ⊗ₘ coefficient s) 2 :=
    congrArg (fun f : H ⊗ H ⟶
      HomologicalComplex.GradedHomology.homologyFunctor.obj T => f 2)
      (HomologicalComplex.GradedHomology.tensorator_naturality (coefficient r) (coefficient s))
  have hι : GradedObject.Monoidal.ιTensorObj H H 1 1 2 rfl ≫ (fr ⊗ₘ fs) 2 =
      (HomologicalComplex.homologyMap (coefficient r) 1 ⊗ₘ
        HomologicalComplex.homologyMap (coefficient s) 1) ≫
          GradedObject.Monoidal.ιTensorObj H H 1 1 2 rfl :=
    GradedObject.Monoidal.ι_tensorHom fr fs 1 1 2 rfl
  have h : GradedObject.Monoidal.ιTensorObj H H 1 1 2 rfl ≫
      HomologicalComplex.GradedHomology.tensorator K K 2 ≫
        HomologicalComplex.homologyMap (coefficient r ⊗ₘ coefficient s) 2 =
      (HomologicalComplex.homologyMap (coefficient r) 1 ⊗ₘ
        HomologicalComplex.homologyMap (coefficient s) 1) ≫
          GradedObject.Monoidal.ιTensorObj H H 1 1 2 rfl ≫
            HomologicalComplex.GradedHomology.tensorator K K 2 := by
    calc
      _ = GradedObject.Monoidal.ιTensorObj H H 1 1 2 rfl ≫
          ((fr ⊗ₘ fs) 2 ≫ HomologicalComplex.GradedHomology.tensorator K K 2) := by rw [hNat]
      _ = (GradedObject.Monoidal.ιTensorObj H H 1 1 2 rfl ≫ (fr ⊗ₘ fs) 2) ≫
          HomologicalComplex.GradedHomology.tensorator K K 2 := by simp only [Category.assoc]
      _ = _ := by rw [hι]; simp only [Category.assoc]
  have hp := ConcreteCategory.congr_hom h (oddClass a ⊗ₜ[R] oddClass b)
  change (HomologicalComplex.homologyMap (coefficient r ⊗ₘ coefficient s) 2).hom (product a b) =
    (HomologicalComplex.GradedHomology.tensorator K K 2).hom
      ((GradedObject.Monoidal.ιTensorObj H H 1 1 2 rfl).hom
        ((HomologicalComplex.homologyMap (coefficient r) 1).hom (oddClass a) ⊗ₜ[R]
          (HomologicalComplex.homologyMap (coefficient s) 1).hom (oddClass b))) at hp
  rw [coefficient_class, coefficient_class] at hp
  exact hp

private lemma class_zero : oddClass (0 : R) = 0 := by
  apply (ModuleCat.mono_iff_injective eH.hom).mp inferInstance
  rw [class_value, map_zero]

private lemma product_zero (b : R) : product 0 b = 0 := by
  simp only [product, summand, class_zero, TensorProduct.zero_tmul, map_zero]

example : (HomologicalComplex.homologyMap (coefficient (2 : R) ⊗ₘ coefficient 1) 2).hom
    (product (1 : R) (1 : R)) ≠ 0 := by
  intro h
  have hp := congrArg detector.hom h
  rw [mapped_product, product_value, map_zero] at hp
  norm_num [R] at hp

example : (HomologicalComplex.homologyMap (coefficient (3 : R) ⊗ₘ coefficient 1) 2).hom
    ((HomologicalComplex.homologyMap (coefficient (2 : R) ⊗ₘ coefficient 1) 2).hom
      (product (1 : R) (1 : R))) = 0 := by
  rw [mapped_product, mapped_product]
  have h : (3 : R) * (2 * 1) = 0 := by norm_num [R]
  rw [h, product_zero]

private abbrev nativeUnitIso :=
  HomologicalComplex.HomologyCoalgebra.LiftedUnitChain.unitIso (R := R)

private abbrev nativeUnitX := singleObjXSelf c 0 N
private abbrev liftedUnitX := singleObjXSelf c 0 (ModuleCat.of R (ULift.{0} R))

private def nativeUnitPoint (a : R) := nativeUnitX.inv.hom a
private def liftedUnitPoint (a : R) := liftedUnitX.inv.hom (ULift.up a)

example : liftedUnitX.hom.hom ((nativeUnitIso.hom.f 0).hom (nativeUnitPoint (2 : R))) =
    (ULift.up (2 : R) : ULift.{0} R) := by
  have h := HomologicalComplex.HomologyCoalgebra.LiftedUnitChain.unitIso_inv_zero
    (R := R) (ULift.up (2 : R))
  have hp := congrArg (nativeUnitIso.hom.f 0).hom h
  let e := (HomologicalComplex.eval MC c 0).mapIso nativeUnitIso
  have hCancel := ModuleCat.hom_inv_apply e (liftedUnitPoint (2 : R))
  have hUp : (nativeUnitIso.hom.f 0).hom (nativeUnitPoint (2 : R)) =
      liftedUnitPoint (2 : R) := hp.symm.trans hCancel
  exact (congrArg liftedUnitX.hom.hom hUp).trans
    (ModuleCat.hom_inv_apply liftedUnitX (ULift.up (2 : R)))

example : nativeUnitX.hom.hom ((nativeUnitIso.inv.f 0).hom (liftedUnitPoint (5 : R))) =
    (5 : R) := by
  have h : nativeUnitIso.inv.f 0 ≫ nativeUnitX.hom = liftedUnitX.hom ≫
      ModuleCat.ofHom (ULift.moduleEquiv : ULift.{0} R ≃ₗ[R] R).toLinearMap := by
    rw [HomologicalComplex.HomologyCoalgebra.LiftedUnitChain.unitIso_inv_zero_coordinate]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hp := ConcreteCategory.congr_hom h (liftedUnitPoint (5 : R))
  change nativeUnitX.hom.hom ((nativeUnitIso.inv.f 0).hom (liftedUnitPoint (5 : R))) =
    (liftedUnitX.hom.hom (liftedUnitPoint (5 : R))).down at hp
  have hv : liftedUnitX.hom.hom (liftedUnitPoint (5 : R)) = ULift.up (5 : R) :=
    ModuleCat.hom_inv_apply liftedUnitX (ULift.up (5 : R))
  exact hp.trans (congrArg ULift.down hv)

end MathlibExtTest.GradedHomologyKoszulUnit
