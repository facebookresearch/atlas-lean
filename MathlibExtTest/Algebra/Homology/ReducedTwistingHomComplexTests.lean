/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.TwistingHomComplexMap
import MathlibExt.Algebra.Homology.TwistingHomComplexModule
import MathlibExt.Algebra.Homology.TwistingMaurerCartanReduced
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Monoidal.Internal.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.NormNum

/-!
# Reduced scalar cochains and twisting Hom transport

Native monoid limits and their opposite construct a two-point coalgebra and
a product coefficient algebra. A reduced cochain has the nonzero coordinate 2;
swapping the coefficient factors moves that coordinate and preserves its sign.
The Hom complex uses the zero Maurer–Cartan cochain, whose equation is proved.

A second integer complex has one nonzero differential, multiplication by 2.
Its nonzero degree-minus-one Hom cochain evaluates the positive source term in
the ordinary odd Hom differential.

A primitive generator u in degree −1 gives a nonzero Maurer–Cartan cochain τ(u)=1.
The counit cochain has bar and cobar differential coordinates −1 and +1, while its
two-sided twisted differential is zero. Reversing the right convolution sign gives
the nonzero integer coordinate 2. The coalgebra structure and the Maurer–Cartan
equation are proved from the actual coproduct and degree-support maps.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open CochainComplex Opposite

namespace MathlibExtTest.ReducedTwistingHom

private def unitProduct (D : Type*) [Category D] [MonoidalCategory D]
    [HasBinaryProduct (𝟙_ D) (𝟙_ D)] :
    LimitCone (pair (Mon.mk (𝟙_ D)) (Mon.mk (𝟙_ D))) :=
  let F := pair (Mon.mk (𝟙_ D)) (Mon.mk (𝟙_ D))
  let c₀ : BinaryFan (𝟙_ D) (𝟙_ D) :=
    BinaryFan.mk (prod.fst : (𝟙_ D) ⨯ (𝟙_ D) ⟶ 𝟙_ D) prod.snd
  let e := pairComp (Mon.mk (𝟙_ D)) (Mon.mk (𝟙_ D)) (Mon.forget D)
  let c : Cone (F ⋙ Mon.forget D) := (Cone.postcompose e.inv).obj c₀
  let hc : IsLimit c :=
    (IsLimit.postcomposeInvEquiv e c₀).symm (prodIsProd (𝟙_ D) (𝟙_ D))
  ⟨Mon.limitCone F c hc, Mon.limitConeIsLimit F c hc⟩

private abbrev M := ModuleCat.{0} ℤ

local instance : ∀ (X Y : GradedObject ℤ M), GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance

local instance : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).obj X) := by
  intros
  infer_instance

local instance : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).flip.obj X) := by
  intros
  infer_instance

local instance : ∀ (X Y Z : GradedObject ℤ M), GradedObject.HasGoodTensor₁₂Tensor X Y Z := by
  intros
  infer_instance

local instance : ∀ (X Y Z : GradedObject ℤ M), GradedObject.HasGoodTensorTensor₂₃ X Y Z := by
  intros
  infer_instance

local instance : ∀ (W X Y Z : GradedObject ℤ M),
    GradedObject.HasTensor₄ObjExt W X Y Z := by
  intros
  infer_instance

private abbrev H := CochainComplex M ℤ
private abbrev I : H := 𝟙_ H
private abbrev algebra : Mon H := (unitProduct H).cone.pt
private abbrev oppositeAlgebra : Mon Hᵒᵖ := (unitProduct Hᵒᵖ).cone.pt
private abbrev A : H := algebra.X
private abbrev C : H := unop oppositeAlgebra.X

private instance : MonObj A := algebra.mon
private instance : ComonObj C := (Comon.MonOpOpToComonObj oppositeAlgebra).comon

private abbrev p₀Mon : algebra ⟶ Mon.mk I :=
  (unitProduct H).cone.π.app ⟨WalkingPair.left⟩
private abbrev p₁Mon : algebra ⟶ Mon.mk I :=
  (unitProduct H).cone.π.app ⟨WalkingPair.right⟩
private abbrev p₀ : A ⟶ I := p₀Mon.hom
private abbrev p₁ : A ⟶ I := p₁Mon.hom

private instance : IsMonHom p₀ := p₀Mon.isMonHom_hom
private instance : IsMonHom p₁ := p₁Mon.isMonHom_hom

private lemma p₀_eq_fst : p₀ = (prod.fst : A ⟶ I) := by
  simp [p₀, p₀Mon, unitProduct, Mon.limitCone, Cone.postcompose,
    pairComp, diagramIsoPair, mapPairIso]
  change (prod.fst : A ⟶ I) ≫ 𝟙 I = prod.fst
  exact Category.comp_id _

private lemma p₁_eq_snd : p₁ = (prod.snd : A ⟶ I) := by
  simp [p₁, p₁Mon, unitProduct, Mon.limitCone, Cone.postcompose,
    pairComp, diagramIsoPair, mapPairIso]
  change (prod.snd : A ⟶ I) ≫ 𝟙 I = prod.snd
  exact Category.comp_id _

private abbrev ι₀ : I ⟶ C :=
  ((unitProduct Hᵒᵖ).cone.π.app ⟨WalkingPair.left⟩).hom.unop
private abbrev ι₁ : I ⟶ C :=
  ((unitProduct Hᵒᵖ).cone.π.app ⟨WalkingPair.right⟩).hom.unop

private def secondScalar : I ⟶ A := prod.lift 0 ((2 : ℤ) • 𝟙 I)
private def scalarMap : C ⟶ A := (prod.lift (0 : I ⟶ A).op secondScalar.op).unop
private abbrev scalarCochain : HomComplex.Cochain C A 0 :=
  HomComplex.Cochain.ofHom scalarMap

private lemma first_zero : ι₀ ≫ scalarMap = 0 := by
  change ((prod.lift (0 : I ⟶ A).op secondScalar.op) ≫ prod.fst).unop = 0
  exact congrArg (fun f : op A ⟶ op I => f.unop)
    (prod.lift_fst (0 : I ⟶ A).op secondScalar.op)

private lemma scalar_first_zero : scalarMap ≫ p₀ = 0 := by
  have h : p₀.op ≫ prod.lift (0 : I ⟶ A).op secondScalar.op = 0 := by
    apply prod.hom_ext
    · simp
    · rw [Category.assoc, prod.lift_snd]
      change (secondScalar ≫ p₀).op = 0
      have hz : secondScalar ≫ p₀ = 0 := by
        rw [p₀_eq_fst]
        change prod.lift (0 : I ⟶ I) ((2 : ℤ) • 𝟙 I) ≫ prod.fst = 0
        exact prod.lift_fst _ _
      exact congrArg (fun f : I ⟶ I => f.op) hz
  change (p₀.op ≫ prod.lift (0 : I ⟶ A).op secondScalar.op).unop = 0
  exact congrArg (fun f : op I ⟶ op I ⨯ op I => f.unop) h

private lemma second_coordinate : ι₁ ≫ scalarMap ≫ p₁ = (2 : ℤ) • 𝟙 I := by
  have hs : ι₁ ≫ scalarMap = secondScalar := by
    change ((prod.lift (0 : I ⟶ A).op secondScalar.op) ≫ prod.snd).unop = _
    exact congrArg (fun f : op A ⟶ op I => f.unop)
      (prod.lift_snd (0 : I ⟶ A).op secondScalar.op)
  rw [← Category.assoc, hs]
  rw [p₁_eq_snd]
  change prod.lift (0 : I ⟶ I) ((2 : ℤ) • 𝟙 I) ≫ prod.snd = (2 : ℤ) • 𝟙 I
  exact prod.lift_snd _ _

example : CochainComplex.IsReducedCochain ι₀ p₀ scalarCochain := by
  constructor
  · rw [← HomComplex.Cochain.ofHom_comp, first_zero]
    exact HomComplex.Cochain.ofHom_zero _ _
  · rw [← HomComplex.Cochain.ofHom_comp, scalar_first_zero]
    exact HomComplex.Cochain.ofHom_zero _ _

private abbrev unitCoordinate : I.X 0 ≅ ModuleCat.of ℤ ℤ :=
  singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)

private def probe (p : A ⟶ I) (f : HomComplex.Cochain C A 0) : ℤ :=
  unitCoordinate.hom.hom
    ((ι₁.f 0 ≫ f.v 0 0 (add_zero 0) ≫ p.f 0).hom (unitCoordinate.inv.hom (1 : ℤ)))

private lemma probe_coordinate (g : C ⟶ A) (p : A ⟶ I) (n : ℤ)
    (hg : ι₁ ≫ g ≫ p = n • 𝟙 I) : probe p (HomComplex.Cochain.ofHom g) = n := by
  unfold probe
  rw [HomComplex.Cochain.ofHom_v]
  change unitCoordinate.hom.hom
    (((ι₁ ≫ g ≫ p).f 0).hom (unitCoordinate.inv.hom (1 : ℤ))) = n
  rw [hg]
  change unitCoordinate.hom.hom (n • unitCoordinate.inv.hom (1 : ℤ)) = n
  rw [map_smul]
  have hu : unitCoordinate.hom.hom (unitCoordinate.inv.hom (1 : ℤ)) = 1 :=
    ConcreteCategory.congr_hom unitCoordinate.inv_hom_id (1 : ℤ)
  rw [hu]
  simp

private lemma original_coordinate : probe p₁ scalarCochain = 2 :=
  probe_coordinate scalarMap p₁ 2 second_coordinate

private lemma original_first_zero : probe p₀ scalarCochain = 0 := by
  apply probe_coordinate
  rw [scalar_first_zero, comp_zero]
  simp

example : scalarCochain ≠ 0 := by
  intro h
  have hv := original_coordinate
  rw [h] at hv
  norm_num [probe] at hv

private abbrev zeroMC : CochainComplex.MaurerCartan (R := ℤ) (C := C) (A := A) :=
  CochainComplex.MaurerCartan.zero

example : CochainComplex.twistedBarDifferential zeroMC.tau scalarCochain = 0 := by
  simp [zeroMC, scalarCochain, CochainComplex.twistedBarDifferential,
    CochainComplex.conv_zero_right]

example : CochainComplex.twistedCobarDifferential zeroMC.tau scalarCochain = 0 := by
  simp [zeroMC, scalarCochain, CochainComplex.twistedCobarDifferential,
    CochainComplex.conv_zero_left]

example :
    ((CochainComplex.twistedHomComplexModule zeroMC.tau zeroMC.isMC).d 0 1).hom
      scalarCochain = 0 := by
  change CochainComplex.twistedDifferentialLinear zeroMC.tau 0 1 scalarCochain = 0
  simp [CochainComplex.twistedDifferentialLinear, zeroMC, scalarCochain,
    CochainComplex.twistedDifferential, CochainComplex.conv_zero_left,
    CochainComplex.conv_zero_right]

private def swapMon : algebra ⟶ algebra :=
  (unitProduct H).isLimit.lift (BinaryFan.mk p₁Mon p₀Mon)
private abbrev swap : A ⟶ A := swapMon.hom
private instance : IsMonHom swap := swapMon.isMonHom_hom

private lemma swap_first : swap ≫ p₀ = p₁ := by
  have h : swapMon ≫ p₀Mon = p₁Mon :=
    (unitProduct H).isLimit.fac (BinaryFan.mk p₁Mon p₀Mon) ⟨WalkingPair.left⟩
  exact congrArg (fun f : algebra ⟶ Mon.mk I => f.hom) h

private lemma swapped_coordinate : probe p₀ (HomComplex.Cochain.ofHom (scalarMap ≫ swap)) = 2 := by
  apply probe_coordinate
  simpa only [Category.assoc, swap_first] using second_coordinate

example : swap ≠ 𝟙 A := by
  intro h
  have hv := swapped_coordinate
  rw [h, Category.comp_id] at hv
  change probe p₀ scalarCochain = 2 at hv
  rw [original_first_zero] at hv
  norm_num at hv

private lemma transported_cochain :
    CochainComplex.twistedHomComplexMapCochain (𝟙 C) swap scalarCochain =
      HomComplex.Cochain.ofHom (scalarMap ≫ swap) := by
  simp [CochainComplex.twistedHomComplexMapCochain, scalarCochain,
    ← HomComplex.Cochain.ofHom_comp]

example :
    probe p₀ (((CochainComplex.twistedHomComplexMap zeroMC (𝟙 C) swap).f 0).hom
      scalarCochain) = 2 := by
  change probe p₀ (CochainComplex.twistedHomComplexMapCochain (𝟙 C) swap
    scalarCochain) = 2
  rw [transported_cochain]
  exact swapped_coordinate

example :
    probe p₀ ((CochainComplex.twistedHomComplexMapHom (𝟙 C) swap)
      (-scalarCochain)) = -2 := by
  rw [map_neg]
  change probe p₀ (-CochainComplex.twistedHomComplexMapCochain (𝟙 C) swap
    scalarCochain) = -2
  rw [transported_cochain, ← HomComplex.Cochain.ofHom_neg]
  apply probe_coordinate
  simp [Category.assoc, swap_first, Preadditive.comp_neg, Preadditive.neg_comp,
    second_coordinate, neg_smul]

private abbrev Z : M := ModuleCat.of ℤ ℤ
private abbrev twice : Z ⟶ Z := ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
private abbrev stepDifferential (n : ℤ) : Z ⟶ Z := if n = -1 then twice else 0
private abbrev E : H := CochainComplex.of (fun _ => Z) stepDifferential (by
  intro n
  by_cases hn : n = -1
  · subst n
    norm_num [stepDifferential]
  · simp [stepDifferential, hn])

private lemma step_value : E.d (-1) 0 = twice := by
  simpa [stepDifferential] using
    CochainComplex.of_d (fun _ => Z) stepDifferential (-1 : ℤ)

private abbrev oddCochain : HomComplex.Cochain E E (-1) :=
  HomComplex.Cochain.single (p := 0) (q := -1) (𝟙 Z) (-1)

example : oddCochain ≠ 0 := by
  intro h
  have hv := HomComplex.Cochain.congr_v h 0 (-1) (by decide)
  have hx := ConcreteCategory.congr_hom hv (1 : ℤ)
  norm_num [oddCochain, HomComplex.Cochain.single] at hx

example : ((HomComplex.δ (-1) 0 oddCochain).v (-1) (-1) (by decide)).hom (1 : ℤ) = 2 := by
  rw [HomComplex.δ_v (-1) 0 (by decide) oddCochain (-1) (-1) (by decide) (-2) 0 rfl rfl]
  rw [step_value]
  norm_num [oddCochain, HomComplex.Cochain.single, twice]

example : ((HomComplex.δ (-1) 0 oddCochain).v 0 0 (by decide)).hom (1 : ℤ) = 2 := by
  rw [HomComplex.δ_v (-1) 0 (by decide) oddCochain 0 0 (by decide) (-1) 1 rfl rfl]
  rw [step_value]
  norm_num [oddCochain, HomComplex.Cochain.single, twice]

/- The primitive coalgebra has its counit and coproduct proved in the actual
monoidal category of integer cochain modules. -/

private theorem cochainTensor_addRight {W X Y Z : H}
    (f : W ⟶ X) (g h : Y ⟶ Z) :
    f ⊗ₘ (g + h) = f ⊗ₘ g + f ⊗ₘ h := by
  apply HomologicalComplex.hom_ext
  intro n
  change (HomologicalComplex.mapBifunctorMap f (g + h)
      (MonoidalCategory.curriedTensor M) (ComplexShape.up ℤ)).f n =
    (HomologicalComplex.mapBifunctorMap f g
      (MonoidalCategory.curriedTensor M) (ComplexShape.up ℤ)).f n +
    (HomologicalComplex.mapBifunctorMap f h
      (MonoidalCategory.curriedTensor M) (ComplexShape.up ℤ)).f n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  simp only [Preadditive.comp_add, HomologicalComplex.ι_mapBifunctorMap,
    HomologicalComplex.add_f_apply, CategoryTheory.Functor.map_add, Preadditive.add_comp]

private theorem cochainTensor_addLeft {W X Y Z : H}
    (f g : W ⟶ X) (h : Y ⟶ Z) :
    (f + g) ⊗ₘ h = f ⊗ₘ h + g ⊗ₘ h := by
  apply HomologicalComplex.hom_ext
  intro n
  change (HomologicalComplex.mapBifunctorMap (f + g) h
      (MonoidalCategory.curriedTensor M) (ComplexShape.up ℤ)).f n =
    (HomologicalComplex.mapBifunctorMap f h
      (MonoidalCategory.curriedTensor M) (ComplexShape.up ℤ)).f n +
    (HomologicalComplex.mapBifunctorMap g h
      (MonoidalCategory.curriedTensor M) (ComplexShape.up ℤ)).f n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  simp only [Preadditive.comp_add, HomologicalComplex.ι_mapBifunctorMap,
    HomologicalComplex.add_f_apply, CategoryTheory.Functor.map_add,
    CategoryTheory.NatTrans.app_add, Preadditive.add_comp]

private instance : MonoidalPreadditive H where
  whiskerLeft_zero := by
    intro X Y Z
    have h := cochainTensor_addRight (𝟙 X) (0 : Y ⟶ Z) 0
    have hc : X ◁ (0 : Y ⟶ Z) + X ◁ (0 : Y ⟶ Z) =
        X ◁ (0 : Y ⟶ Z) + 0 := by
      simpa only [zero_add, add_zero, MonoidalCategory.id_tensorHom] using h.symm
    exact add_left_cancel hc
  zero_whiskerRight := by
    intro X Y Z
    have h := cochainTensor_addLeft (0 : Y ⟶ Z) 0 (𝟙 X)
    have hc : (0 : Y ⟶ Z) ▷ X + (0 : Y ⟶ Z) ▷ X =
        (0 : Y ⟶ Z) ▷ X + 0 := by
      simpa only [zero_add, add_zero, MonoidalCategory.tensorHom_id] using h.symm
    exact add_left_cancel hc
  whiskerLeft_add := by
    intro X Y Z f g
    simpa only [MonoidalCategory.id_tensorHom] using cochainTensor_addRight (𝟙 X) f g
  add_whiskerRight := by
    intro X Y Z f g
    simpa only [MonoidalCategory.tensorHom_id] using cochainTensor_addLeft f g (𝟙 X)

private abbrev primitiveU : H :=
  (HomologicalComplex.single M (ComplexShape.up ℤ) (-1)).obj Z

private abbrev primitiveC : H := I ⊞ primitiveU

private def primitiveCounit : primitiveC ⟶ I := biprod.desc (𝟙 I) 0

private def primitiveComul : primitiveC ⟶ primitiveC ⊗ primitiveC :=
  biprod.desc
    ((λ_ I).inv ≫
      ((biprod.inl : I ⟶ primitiveC) ⊗ₘ (biprod.inl : I ⟶ primitiveC)))
    ((λ_ primitiveU).inv ≫
        ((biprod.inl : I ⟶ primitiveC) ⊗ₘ (biprod.inr : primitiveU ⟶ primitiveC)) +
      (ρ_ primitiveU).inv ≫
        ((biprod.inr : primitiveU ⟶ primitiveC) ⊗ₘ (biprod.inl : I ⟶ primitiveC)))

private instance : ComonObj primitiveC where
  counit := primitiveCounit
  comul := primitiveComul
  counit_comul := by
    apply biprod.hom_ext'
    · simp only [← Category.assoc, primitiveComul, biprod.inl_desc]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, primitiveCounit, biprod.inl_desc,
        MonoidalCategory.id_tensorHom]
      monoidal
    · simp only [← Category.assoc, primitiveComul, biprod.inr_desc]
      simp only [Category.assoc, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerRight,
            MonoidalCategory.tensorHom_comp_whiskerRight_assoc,
        primitiveCounit, biprod.inl_desc, biprod.inr_desc,
        MonoidalPreadditive.zero_tensor, zero_comp, comp_zero, add_zero, zero_add,
        MonoidalCategory.id_tensorHom]
      monoidal
  comul_counit := by
    apply biprod.hom_ext'
    · simp only [← Category.assoc, primitiveComul, biprod.inl_desc]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc, primitiveCounit, biprod.inl_desc,
        MonoidalCategory.tensorHom_id]
      monoidal
    · simp only [← Category.assoc, primitiveComul, biprod.inr_desc]
      simp only [Category.assoc, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerLeft,
            MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
        primitiveCounit, biprod.inl_desc, biprod.inr_desc,
        MonoidalPreadditive.tensor_zero, zero_comp, comp_zero, add_zero, zero_add,
        MonoidalCategory.tensorHom_id]
      monoidal
  comul_assoc := by
    apply biprod.hom_ext'
    · simp only [← Category.assoc, primitiveComul, biprod.inl_desc]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
            MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, biprod.inl_desc]
      monoidal
    · simp only [← Category.assoc, primitiveComul, biprod.inr_desc]
      simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerLeft,
            MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
        MonoidalCategory.tensorHom_comp_whiskerRight,
            MonoidalCategory.tensorHom_comp_whiskerRight_assoc,
        biprod.inl_desc, biprod.inr_desc,
        MonoidalPreadditive.tensor_add, MonoidalPreadditive.add_tensor]
      simp only [add_assoc]
      congr 1
      · monoidal
      · congr 1 <;> monoidal

private abbrev primitiveUCoordinate : primitiveU.X (-1) ≅ Z :=
  singleObjXSelf (ComplexShape.up ℤ) (-1) Z

private abbrev primitiveTau : HomComplex.Cochain primitiveC I 1 :=
  HomComplex.Cochain.single (p := -1) (q := 0)
    ((biprod.snd : primitiveC ⟶ primitiveU).f (-1) ≫
      primitiveUCoordinate.hom ≫ unitCoordinate.inv) 1

private def primitiveProbe : HomComplex.Cochain primitiveC I 1 →+ ℤ where
  toFun f := unitCoordinate.hom.hom
    ((f.v (-1) 0 (by decide)).hom
      (((biprod.inr : primitiveU ⟶ primitiveC).f (-1)).hom
        (primitiveUCoordinate.inv.hom (1 : ℤ))))
  map_zero' := by simp
  map_add' := by
    intro f g
    change unitCoordinate.hom.hom
        (((f.v (-1) 0 (by decide)).hom
          (((biprod.inr : primitiveU ⟶ primitiveC).f (-1)).hom
            (primitiveUCoordinate.inv.hom (1 : ℤ)))) +
        ((g.v (-1) 0 (by decide)).hom
          (((biprod.inr : primitiveU ⟶ primitiveC).f (-1)).hom
            (primitiveUCoordinate.inv.hom (1 : ℤ))))) =
      unitCoordinate.hom.hom
        ((f.v (-1) 0 (by decide)).hom
          (((biprod.inr : primitiveU ⟶ primitiveC).f (-1)).hom
            (primitiveUCoordinate.inv.hom (1 : ℤ)))) +
      unitCoordinate.hom.hom
        ((g.v (-1) 0 (by decide)).hom
          (((biprod.inr : primitiveU ⟶ primitiveC).f (-1)).hom
            (primitiveUCoordinate.inv.hom (1 : ℤ))))
    exact map_add _ _ _

private lemma primitiveProbe_tau : primitiveProbe primitiveTau = 1 := by
  have hprojection :
      (biprod.inr : primitiveU ⟶ primitiveC).f (-1) ≫
        (biprod.snd : primitiveC ⟶ primitiveU).f (-1) =
      𝟙 (primitiveU.X (-1)) := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      HomologicalComplex.congr_hom
        (biprod.inr_snd : (biprod.inr : primitiveU ⟶ primitiveC) ≫
          (biprod.snd : primitiveC ⟶ primitiveU) = 𝟙 primitiveU) (-1)
  have hvalue :
      ((biprod.snd : primitiveC ⟶ primitiveU).f (-1)).hom
        (((biprod.inr : primitiveU ⟶ primitiveC).f (-1)).hom
          (primitiveUCoordinate.inv.hom (1 : ℤ))) =
      primitiveUCoordinate.inv.hom (1 : ℤ) :=
    ConcreteCategory.congr_hom hprojection (primitiveUCoordinate.inv.hom (1 : ℤ))
  change unitCoordinate.hom.hom
      (unitCoordinate.inv.hom
        (primitiveUCoordinate.hom.hom
          (((biprod.snd : primitiveC ⟶ primitiveU).f (-1)).hom
            (((biprod.inr : primitiveU ⟶ primitiveC).f (-1)).hom
              (primitiveUCoordinate.inv.hom (1 : ℤ)))))) = 1
  rw [hvalue]
  have hu : primitiveUCoordinate.hom.hom
      (primitiveUCoordinate.inv.hom (1 : ℤ)) = 1 :=
    ConcreteCategory.congr_hom primitiveUCoordinate.inv_hom_id (1 : ℤ)
  rw [hu]
  exact ConcreteCategory.congr_hom unitCoordinate.inv_hom_id (1 : ℤ)

private lemma primitiveDegreeTwo_zero
    (f : HomComplex.Cochain primitiveC I 2) : f = 0 := by
  apply HomComplex.Cochain.ext
  intro p q hpq
  by_cases hq : q = 0
  · rcases hq with rfl
    have hp0 : p ≠ 0 := by
      intro h
      subst p
      norm_num at hpq
    have hpm : p ≠ -1 := by
      intro h
      subst p
      norm_num at hpq
    have hI : IsZero (I.X p) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ M) p hp0
    have hU : IsZero (primitiveU.X p) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) Z p hpm
    have hC : IsZero (primitiveC.X p) := by
      rw [IsZero.iff_id_eq_zero]
      have htotal :
          𝟙 (primitiveC.X p) =
            (biprod.fst : primitiveC ⟶ I).f p ≫
                (biprod.inl : I ⟶ primitiveC).f p +
              (biprod.snd : primitiveC ⟶ primitiveU).f p ≫
                (biprod.inr : primitiveU ⟶ primitiveC).f p := by
        simpa only [HomologicalComplex.comp_f, HomologicalComplex.add_f_apply,
          HomologicalComplex.id_f] using
          HomologicalComplex.congr_hom
            (biprod.total : (biprod.fst : primitiveC ⟶ I) ≫
                (biprod.inl : I ⟶ primitiveC) +
              (biprod.snd : primitiveC ⟶ primitiveU) ≫
                (biprod.inr : primitiveU ⟶ primitiveC) = 𝟙 primitiveC).symm p
      have hf : (biprod.fst : primitiveC ⟶ I).f p = 0 := hI.eq_of_tgt _ _
      have hg : (biprod.snd : primitiveC ⟶ primitiveU).f p = 0 := hU.eq_of_tgt _ _
      simpa only [hf, hg, zero_comp, zero_add] using htotal
    exact hC.eq_of_src _ _
  · have hI : IsZero (I.X q) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ M) q hq
    exact hI.eq_of_tgt _ _

private def primitiveMC : CochainComplex.MaurerCartan
    (R := ℤ) (C := primitiveC) (A := I) where
  tau := primitiveTau
  isMC := by
    unfold CochainComplex.IsMaurerCartan
    have hzero : ∀ (n : ℤ), n = 2 →
        ∀ f : HomComplex.Cochain primitiveC I n, f = 0 := by
      intro n hn f
      subst n
      exact primitiveDegreeTwo_zero f
    exact hzero (1 + 1) (by decide)
      (HomComplex.δ 1 (1 + 1) primitiveTau + conv primitiveTau primitiveTau)

private abbrev primitiveUnit : HomComplex.Cochain primitiveC I 0 :=
  CochainComplex.convOne (R := ℤ) (C := primitiveC) (A := I)

private lemma primitiveUnit_delta : HomComplex.δ 0 1 primitiveUnit = 0 := by
  simp [primitiveUnit, CochainComplex.convOne]

private lemma primitiveUnit_left : conv primitiveUnit primitiveTau = primitiveTau := by
  have h := CochainComplex.conv_one_left primitiveTau
  have hcast :
      cast (congrArg (HomComplex.Cochain primitiveC I) (zero_add (1 : ℤ)))
          (conv primitiveUnit primitiveTau) = conv primitiveUnit primitiveTau := by
    rfl
  exact hcast.symm.trans h

private lemma primitiveUnit_right : conv primitiveTau primitiveUnit = primitiveTau := by
  have h := CochainComplex.conv_one_right primitiveTau
  have hcast :
      cast (congrArg (HomComplex.Cochain primitiveC I) (add_zero (1 : ℤ)))
          (conv primitiveTau primitiveUnit) = conv primitiveTau primitiveUnit := by
    rfl
  exact hcast.symm.trans h

private lemma primitive_bar_unit :
    CochainComplex.twistedBarDifferential primitiveTau primitiveUnit = -primitiveTau := by
  simp [CochainComplex.twistedBarDifferential, primitiveUnit_delta, primitiveUnit_left]

private lemma primitive_cobar_unit :
    CochainComplex.twistedCobarDifferential primitiveTau primitiveUnit = primitiveTau := by
  simp [CochainComplex.twistedCobarDifferential, primitiveUnit_delta, primitiveUnit_right]

private lemma primitive_full_unit :
    CochainComplex.twistedDifferential primitiveTau primitiveUnit = 0 := by
  simp [CochainComplex.twistedDifferential, primitiveUnit_delta,
    primitiveUnit_left, primitiveUnit_right]

example : primitiveMC.tau ≠ 0 := by
  change primitiveTau ≠ 0
  intro h
  have hv := primitiveProbe_tau
  rw [h, map_zero] at hv
  norm_num at hv

example :
    primitiveProbe
      (CochainComplex.twistedBarDifferential primitiveMC.tau primitiveUnit) = -1 := by
  change primitiveProbe
      (CochainComplex.twistedBarDifferential primitiveTau primitiveUnit) = -1
  rw [primitive_bar_unit, map_neg, primitiveProbe_tau]

example :
    primitiveProbe
      (CochainComplex.twistedCobarDifferential primitiveMC.tau primitiveUnit) = 1 := by
  change primitiveProbe
      (CochainComplex.twistedCobarDifferential primitiveTau primitiveUnit) = 1
  rw [primitive_cobar_unit, primitiveProbe_tau]

example :
    primitiveProbe
      (((CochainComplex.twistedHomComplexModule primitiveMC.tau primitiveMC.isMC).d 0 1).hom
        primitiveUnit) = 0 := by
  change primitiveProbe
      (CochainComplex.twistedDifferentialLinear primitiveTau 0 1 primitiveUnit) = 0
  simp [CochainComplex.twistedDifferentialLinear, primitive_full_unit]

example :
    primitiveProbe (HomComplex.δ 0 1 primitiveUnit +
      cast (congrArg (HomComplex.Cochain primitiveC I) (add_zero (1 : ℤ)))
        (conv primitiveTau primitiveUnit) +
      cast (congrArg (HomComplex.Cochain primitiveC I) (zero_add (1 : ℤ)))
        (conv primitiveUnit primitiveTau)) = 2 ∧
    HomComplex.δ 0 1 primitiveUnit +
      cast (congrArg (HomComplex.Cochain primitiveC I) (add_zero (1 : ℤ)))
        (conv primitiveTau primitiveUnit) +
      cast (congrArg (HomComplex.Cochain primitiveC I) (zero_add (1 : ℤ)))
        (conv primitiveUnit primitiveTau) ≠ 0 := by
  have hflip : HomComplex.δ 0 1 primitiveUnit +
      cast (congrArg (HomComplex.Cochain primitiveC I) (add_zero (1 : ℤ)))
        (conv primitiveTau primitiveUnit) +
      cast (congrArg (HomComplex.Cochain primitiveC I) (zero_add (1 : ℤ)))
        (conv primitiveUnit primitiveTau) =
      primitiveTau + primitiveTau := by
    rw [primitiveUnit_delta]
    have hr :
        cast (congrArg (HomComplex.Cochain primitiveC I) (add_zero (1 : ℤ)))
          (conv primitiveTau primitiveUnit) = primitiveTau :=
      CochainComplex.conv_one_right primitiveTau
    have hl :
        cast (congrArg (HomComplex.Cochain primitiveC I) (zero_add (1 : ℤ)))
          (conv primitiveUnit primitiveTau) = primitiveTau :=
      CochainComplex.conv_one_left primitiveTau
    rw [hr, hl, zero_add]
  have hvalue : primitiveProbe (HomComplex.δ 0 1 primitiveUnit +
      cast (congrArg (HomComplex.Cochain primitiveC I) (add_zero (1 : ℤ)))
        (conv primitiveTau primitiveUnit) +
      cast (congrArg (HomComplex.Cochain primitiveC I) (zero_add (1 : ℤ)))
        (conv primitiveUnit primitiveTau)) = 2 := by
    rw [hflip, map_add, primitiveProbe_tau]
    norm_num
  refine ⟨hvalue, ?_⟩
  intro h
  rw [h, map_zero] at hvalue
  norm_num at hvalue

section MinimalTransport

variable {S : Type*} [CommRing S]
variable {P Q : CochainComplex (ModuleCat S) ℤ}

/- These unknown source/target complexes have no monoid or comonoid data. -/
example {n : ℤ} (f : HomComplex.Cochain P Q n) :
    CochainComplex.twistedHomComplexMapCochain (𝟙 P) (𝟙 Q) f = f ∧
    CochainComplex.twistedHomComplexMapHom (𝟙 P) (𝟙 Q) f = f := by
  constructor
  · exact CochainComplex.twistedHomComplexMapCochain_id f
  · change CochainComplex.twistedHomComplexMapCochain (𝟙 P) (𝟙 Q) f = f
    exact CochainComplex.twistedHomComplexMapCochain_id f

end MinimalTransport

end MathlibExtTest.ReducedTwistingHom
