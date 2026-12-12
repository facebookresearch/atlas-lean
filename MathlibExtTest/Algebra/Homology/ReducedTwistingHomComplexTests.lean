/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.TwistingHomComplexMap
import MathlibExt.RingTheory.DifferentialGraded.CoradicalFiltration
import MathlibExt.RingTheory.DifferentialGraded.ReducedKernels
import MathlibExt.RingTheory.DifferentialGraded.TwistingConilpotentPredicates
import MathlibExt.Algebra.Homology.ConvSummability
import MathlibExt.Algebra.Homology.TensorDifferentialUpInt
import MathlibExt.CategoryTheory.DGSource.CochainTensorSummands
import MathlibExt.Algebra.Homology.TensorHomFunctoriality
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
import Mathlib.Tactic.FinCases
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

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
open CategoryTheory.MonoidalCategory.TensorPower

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

@[reassoc]
private lemma wholeTensor_add {K₁ L₁ K₂ L₂ : H}
    (f : K₁ ⟶ L₁) (g h : K₂ ⟶ L₂) :
    f ⊗ₘ (g + h) = f ⊗ₘ g + f ⊗ₘ h := by
  change HomologicalComplex.tensorHom f (g + h) =
    HomologicalComplex.tensorHom f g + HomologicalComplex.tensorHom f h
  simpa [Fin.sum_univ_two] using HomologicalComplex.tensorHom_sum f
    (Finset.univ : Finset (Fin 2))
    (fun i : Fin 2 => Fin.cases g (fun _ : Fin 1 => h) i)

@[reassoc]
private lemma wholeAdd_tensor {K₁ L₁ K₂ L₂ : H}
    (f g : K₁ ⟶ L₁) (h : K₂ ⟶ L₂) :
    (f + g) ⊗ₘ h = f ⊗ₘ h + g ⊗ₘ h := by
  change HomologicalComplex.tensorHom (f + g) h =
    HomologicalComplex.tensorHom f h + HomologicalComplex.tensorHom g h
  simpa [Fin.sum_univ_two] using HomologicalComplex.sum_tensorHom
    (Finset.univ : Finset (Fin 2))
    (fun i : Fin 2 => Fin.cases f (fun _ : Fin 1 => g) i) h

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
  ext n
  change (HomologicalComplex.mapBifunctorMap f (g + h)
      (MonoidalCategory.curriedTensor M) (ComplexShape.up ℤ)).f n =
    (HomologicalComplex.mapBifunctorMap f g
      (MonoidalCategory.curriedTensor M) (ComplexShape.up ℤ)).f n +
    (HomologicalComplex.mapBifunctorMap f h
      (MonoidalCategory.curriedTensor M) (ComplexShape.up ℤ)).f n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  simp only [Preadditive.comp_add, HomologicalComplex.ι_mapBifunctorMap,
    HomologicalComplex.add_f, CategoryTheory.Functor.map_add, Preadditive.add_comp]

private theorem cochainTensor_addLeft {W X Y Z : H}
    (f g : W ⟶ X) (h : Y ⟶ Z) :
    (f + g) ⊗ₘ h = f ⊗ₘ h + g ⊗ₘ h := by
  ext n
  change (HomologicalComplex.mapBifunctorMap (f + g) h
      (MonoidalCategory.curriedTensor M) (ComplexShape.up ℤ)).f n =
    (HomologicalComplex.mapBifunctorMap f h
      (MonoidalCategory.curriedTensor M) (ComplexShape.up ℤ)).f n +
    (HomologicalComplex.mapBifunctorMap g h
      (MonoidalCategory.curriedTensor M) (ComplexShape.up ℤ)).f n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  simp only [Preadditive.comp_add, HomologicalComplex.ι_mapBifunctorMap,
    HomologicalComplex.add_f, CategoryTheory.Functor.map_add, Preadditive.add_comp]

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
        HomologicalComplex.zero_tensorHom, zero_comp, comp_zero, add_zero, zero_add,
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
        HomologicalComplex.tensorHom_zero, zero_comp, comp_zero, add_zero, zero_add,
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
        wholeTensor_add, wholeAdd_tensor]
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
  ext p q hpq
  by_cases hq : q = 0
  · subst q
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
        simpa only [HomologicalComplex.comp_f, HomologicalComplex.add_f,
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
    change HomComplex.δ 1 2 primitiveTau + conv primitiveTau primitiveTau = 0
    exact primitiveDegreeTwo_zero
      (HomComplex.δ 1 2 primitiveTau + conv primitiveTau primitiveTau)

private abbrev primitiveUnit : HomComplex.Cochain primitiveC I 0 :=
  CochainComplex.convOne (R := ℤ) (C := primitiveC) (A := I)

private lemma primitiveUnit_delta : HomComplex.δ 0 1 primitiveUnit = 0 := by
  simp [primitiveUnit, CochainComplex.convOne]

private lemma primitiveUnit_left : conv primitiveUnit primitiveTau = primitiveTau := by
  simpa only [primitiveUnit] using (CochainComplex.conv_one_left primitiveTau)

private lemma primitiveUnit_right : conv primitiveTau primitiveUnit = primitiveTau := by
  simpa only [primitiveUnit] using (CochainComplex.conv_one_right primitiveTau)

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
      conv primitiveTau primitiveUnit + conv primitiveUnit primitiveTau) = 2 ∧
    HomComplex.δ 0 1 primitiveUnit +
      conv primitiveTau primitiveUnit + conv primitiveUnit primitiveTau ≠ 0 := by
  have hflip : HomComplex.δ 0 1 primitiveUnit +
      conv primitiveTau primitiveUnit + conv primitiveUnit primitiveTau =
      primitiveTau + primitiveTau := by
    rw [primitiveUnit_delta, primitiveUnit_left, primitiveUnit_right, zero_add]
  have hvalue : primitiveProbe (HomComplex.δ 0 1 primitiveUnit +
      conv primitiveTau primitiveUnit + conv primitiveUnit primitiveTau) = 2 := by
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

section CoradicalGroupLike

local instance : ComonObj I := ComonObj.instTensorUnit H

private abbrev opFirst : oppositeAlgebra ⟶ Mon.mk (op I) :=
  (unitProduct Hᵒᵖ).cone.π.app ⟨WalkingPair.left⟩

private abbrev opSecond : oppositeAlgebra ⟶ Mon.mk (op I) :=
  (unitProduct Hᵒᵖ).cone.π.app ⟨WalkingPair.right⟩

private lemma group_counit_first :
    ι₀ ≫ ComonObj.counit (X := C) = 𝟙 I := by
  have h := IsMonHom.one_hom opFirst.hom
  exact congrArg (fun f : 𝟙_ Hᵒᵖ ⟶ op I => f.unop) h

private lemma group_counit_second :
    ι₁ ≫ ComonObj.counit (X := C) = 𝟙 I := by
  have h := IsMonHom.one_hom opSecond.hom
  exact congrArg (fun f : 𝟙_ Hᵒᵖ ⟶ op I => f.unop) h

private lemma group_comul_first :
    ι₀ ≫ ComonObj.comul (X := C) =
      (λ_ I).inv ≫ (ι₀ ⊗ₘ ι₀) := by
  have h := IsMonHom.mul_hom opFirst.hom
  exact congrArg
    (fun f : oppositeAlgebra.X ⊗ oppositeAlgebra.X ⟶ op I => f.unop) h

private lemma group_comul_second :
    ι₁ ≫ ComonObj.comul (X := C) =
      (λ_ I).inv ≫ (ι₁ ⊗ₘ ι₁) := by
  have h := IsMonHom.mul_hom opSecond.hom
  exact congrArg
    (fun f : oppositeAlgebra.X ⊗ oppositeAlgebra.X ⟶ op I => f.unop) h

private instance : IsComonHom ι₀ where
  hom_counit := group_counit_first
  hom_comul := group_comul_first

private instance : IsComonHom ι₁ where
  hom_counit := group_counit_second
  hom_comul := group_comul_second

private lemma group_hom_ext {Y : H} {f g : C ⟶ Y}
    (h₀ : ι₀ ≫ f = ι₀ ≫ g) (h₁ : ι₁ ≫ f = ι₁ ≫ g) : f = g := by
  apply Quiver.Hom.op_inj
  apply prod.hom_ext
  · change (ι₀ ≫ f).op = (ι₀ ≫ g).op
    exact congrArg (fun h : I ⟶ Y => h.op) h₀
  · change (ι₁ ≫ f).op = (ι₁ ≫ g).op
    exact congrArg (fun h : I ⟶ Y => h.op) h₁

private def groupDetector : C ⟶ I :=
  (prod.lift (0 : I ⟶ I).op (𝟙 I).op).unop

private lemma groupDetector_first : ι₀ ≫ groupDetector = 0 := by
  change ((prod.lift (0 : I ⟶ I).op (𝟙 I).op) ≫ prod.fst).unop = 0
  exact congrArg (fun f : op I ⟶ op I => f.unop) (prod.lift_fst _ _)

private lemma groupDetector_second : ι₁ ≫ groupDetector = 𝟙 I := by
  change ((prod.lift (0 : I ⟶ I).op (𝟙 I).op) ≫ prod.snd).unop = 𝟙 I
  exact congrArg (fun f : op I ⟶ op I => f.unop) (prod.lift_snd _ _)

private abbrev groupReduced : C ⟶ C ⊗ C :=
  CochainComplex.canonRedComul ι₀

private lemma groupReduced_laws : CochainComplex.IsRedComul ι₀ groupReduced :=
  CochainComplex.canonIsRedComul ι₀ group_counit_first group_comul_first

private lemma group_comul_detect :
    ComonObj.comul (X := C) ≫ (groupDetector ⊗ₘ groupDetector) =
      groupDetector ≫ (λ_ I).inv := by
  apply group_hom_ext
  · simp only [← Category.assoc, group_comul_first]
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      groupDetector_first, HomologicalComplex.zero_tensorHom,
      zero_comp, comp_zero]
  · simp only [← Category.assoc, group_comul_second]
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      groupDetector_second, MonoidalCategory.id_tensorHom_id,
      Category.comp_id, Category.id_comp]

private lemma groupReduced_detect :
    groupReduced ≫ (groupDetector ⊗ₘ groupDetector) =
      groupDetector ≫ (λ_ I).inv := by
  have hL :
      ((λ_ C).inv ≫ (ι₀ ⊗ₘ 𝟙 C)) ≫
        (groupDetector ⊗ₘ groupDetector) = 0 := by
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      groupDetector_first, Category.id_comp, HomologicalComplex.zero_tensorHom, comp_zero]
  have hR :
      ((ρ_ C).inv ≫ (𝟙 C ⊗ₘ ι₀)) ≫
        (groupDetector ⊗ₘ groupDetector) = 0 := by
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      groupDetector_first, Category.id_comp, HomologicalComplex.tensorHom_zero, comp_zero]
  have hU :
      (ComonObj.counit (X := C) ≫ (λ_ I).inv ≫ (ι₀ ⊗ₘ ι₀)) ≫
        (groupDetector ⊗ₘ groupDetector) = 0 := by
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      groupDetector_first, HomologicalComplex.zero_tensorHom, comp_zero]
  change CochainComplex.canonRedComul ι₀ ≫
    (groupDetector ⊗ₘ groupDetector) = _
  unfold CochainComplex.canonRedComul
  simp only [Preadditive.add_comp, Preadditive.sub_comp, hL, hR, hU,
    group_comul_detect, sub_zero, add_zero]

private noncomputable def groupPowerDetector :
    ∀ n : ℕ, tensorPowObj C (n + 1) ⟶ I
  | 0 => (λ_ C).hom ≫ groupDetector
  | n + 1 => (groupPowerDetector n ⊗ₘ groupDetector) ≫ (λ_ I).hom

private lemma group_iterate_detect (n : ℕ) :
    CochainComplex.redComulPowFrom groupReduced n ≫ groupPowerDetector n =
      groupDetector := by
  induction n with
  | zero =>
    change (λ_ C).inv ≫ ((λ_ C).hom ≫ groupDetector) = groupDetector
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  | succ n ih =>
    change
      (groupReduced ≫
        (CochainComplex.redComulPowFrom groupReduced n ⊗ₘ 𝟙 C)) ≫
          ((groupPowerDetector n ⊗ₘ groupDetector) ≫ (λ_ I).hom) = groupDetector
    have ht :
        (CochainComplex.redComulPowFrom groupReduced n ⊗ₘ 𝟙 C) ≫
          (groupPowerDetector n ⊗ₘ groupDetector) =
        (CochainComplex.redComulPowFrom groupReduced n ≫
          groupPowerDetector n) ⊗ₘ groupDetector := by
      simpa only [Category.id_comp] using MonoidalCategory.tensorHom_comp_tensorHom
        (CochainComplex.redComulPowFrom groupReduced n) (𝟙 C)
        (groupPowerDetector n) groupDetector
    simp only [Category.assoc]
    rw [ht, ih, ← Category.assoc, groupReduced_detect,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]

private abbrev groupPoint : C.X 0 :=
  (ι₁.f 0).hom (unitCoordinate.inv.hom (1 : ℤ))

private lemma group_point_detect :
    (groupDetector.f 0).hom groupPoint = unitCoordinate.inv.hom (1 : ℤ) := by
  have h := HomologicalComplex.congr_hom groupDetector_second 0
  exact ConcreteCategory.congr_hom h (unitCoordinate.inv.hom (1 : ℤ))

private lemma group_not_in_stage (n : ℕ) :
    ¬ CochainComplex.IsInFilt groupReduced n 0 groupPoint := by
  intro hx
  have hzero : ((CochainComplex.redComulPowFrom groupReduced (n + 1)).f 0).hom
      groupPoint = 0 := hx
  have h := HomologicalComplex.congr_hom (group_iterate_detect (n + 1)) 0
  have hv := ConcreteCategory.congr_hom h groupPoint
  change (groupPowerDetector (n + 1)).f 0
      (((CochainComplex.redComulPowFrom groupReduced (n + 1)).f 0).hom groupPoint) =
    (groupDetector.f 0).hom groupPoint at hv
  rw [hzero, map_zero, group_point_detect] at hv
  have hv' := congrArg unitCoordinate.hom.hom hv
  rw [map_zero] at hv'
  have hi := ConcreteCategory.congr_hom unitCoordinate.inv_hom_id (1 : ℤ)
  rw [hi] at hv'
  norm_num at hv'

example : ∀ n : ℕ, ¬ CochainComplex.IsInFilt groupReduced n 0 groupPoint :=
  group_not_in_stage

example : ¬ CochainComplex.IsConilpotent ι₀ groupReduced := by
  intro h
  obtain ⟨n, hn⟩ := h.2 0 groupPoint
  exact group_not_in_stage n hn

example :
    CochainComplex.IsRedComul ι₀ groupReduced ↔
      IsComonHom ι₀ ∧ groupReduced = CochainComplex.canonRedComul ι₀ :=
  CochainComplex.isRedComul_iff ι₀ groupReduced

end CoradicalGroupLike

section LengthTwoCoradical

local instance : ComonObj I := ComonObj.instTensorUnit H

private abbrev threeC : H := I ⊞ (I ⊞ I)
private abbrev threeUnit : I ⟶ threeC := biprod.inl
private abbrev threePrimitive : I ⟶ threeC :=
  (biprod.inl : I ⟶ I ⊞ I) ≫ biprod.inr
private abbrev threeWord : I ⟶ threeC :=
  (biprod.inr : I ⟶ I ⊞ I) ≫ biprod.inr
private def threeCounit : threeC ⟶ I := biprod.desc (𝟙 I) 0

private def threeComul : threeC ⟶ threeC ⊗ threeC :=
  biprod.desc ((λ_ I).inv ≫ (threeUnit ⊗ₘ threeUnit))
    (biprod.desc
      ((λ_ I).inv ≫ (threeUnit ⊗ₘ threePrimitive) +
        (λ_ I).inv ≫ (threePrimitive ⊗ₘ threeUnit))
      ((λ_ I).inv ≫ (threeUnit ⊗ₘ threeWord) +
        (λ_ I).inv ≫ (threePrimitive ⊗ₘ threePrimitive) +
        (λ_ I).inv ≫ (threeWord ⊗ₘ threeUnit)))

private lemma three_hom_ext {Y : H} {f g : threeC ⟶ Y}
    (h₀ : threeUnit ≫ f = threeUnit ≫ g)
    (h₁ : threePrimitive ≫ f = threePrimitive ≫ g)
    (h₂ : threeWord ≫ f = threeWord ≫ g) : f = g := by
  apply biprod.hom_ext'
  · exact h₀
  · apply biprod.hom_ext'
    · simpa only [threePrimitive, Category.assoc] using h₁
    · simpa only [threeWord, Category.assoc] using h₂

private lemma three_counit_unit : threeUnit ≫ threeCounit = 𝟙 I := by
  exact biprod.inl_desc _ _

private lemma three_counit_primitive : threePrimitive ≫ threeCounit = 0 := by
  simp only [threePrimitive, threeCounit, Category.assoc, biprod.inr_desc, comp_zero]

private lemma three_counit_word : threeWord ≫ threeCounit = 0 := by
  simp only [threeWord, threeCounit, Category.assoc, biprod.inr_desc, comp_zero]

private lemma three_comul_unit :
    threeUnit ≫ threeComul = (λ_ I).inv ≫ (threeUnit ⊗ₘ threeUnit) :=
  biprod.inl_desc _ _

private lemma three_comul_primitive :
    threePrimitive ≫ threeComul =
      (λ_ I).inv ≫ (threeUnit ⊗ₘ threePrimitive) +
        (λ_ I).inv ≫ (threePrimitive ⊗ₘ threeUnit) := by
  simp only [threePrimitive, threeComul, Category.assoc,
    biprod.inr_desc, biprod.inl_desc]

private lemma three_comul_word :
    threeWord ≫ threeComul =
      (λ_ I).inv ≫ (threeUnit ⊗ₘ threeWord) +
        (λ_ I).inv ≫ (threePrimitive ⊗ₘ threePrimitive) +
        (λ_ I).inv ≫ (threeWord ⊗ₘ threeUnit) := by
  simp only [threeWord, threeComul, Category.assoc, biprod.inr_desc]

private instance : ComonObj threeC where
  counit := threeCounit
  comul := threeComul
  counit_comul := by
    apply three_hom_ext
    · simp only [← Category.assoc, three_comul_unit]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, three_counit_unit,
        MonoidalCategory.id_tensorHom]
      monoidal
    · simp only [← Category.assoc, three_comul_primitive]
      simp only [Category.assoc, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc,
        three_counit_unit, three_counit_primitive, HomologicalComplex.zero_tensorHom,
        comp_zero, zero_comp, add_zero, MonoidalCategory.id_tensorHom]
      monoidal
    · simp only [← Category.assoc, three_comul_word]
      simp only [Category.assoc, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc,
        three_counit_unit, three_counit_primitive, three_counit_word,
        HomologicalComplex.zero_tensorHom, comp_zero, zero_comp,
        add_zero, MonoidalCategory.id_tensorHom]
      monoidal
  comul_counit := by
    apply three_hom_ext
    · simp only [← Category.assoc, three_comul_unit]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc, three_counit_unit,
        MonoidalCategory.tensorHom_id]
      monoidal
    · simp only [← Category.assoc, three_comul_primitive]
      simp only [Category.assoc, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
        three_counit_unit, three_counit_primitive, HomologicalComplex.tensorHom_zero,
        comp_zero, zero_comp, zero_add, MonoidalCategory.tensorHom_id]
      monoidal
    · simp only [← Category.assoc, three_comul_word]
      simp only [Category.assoc, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
        three_counit_unit, three_counit_primitive, three_counit_word,
        HomologicalComplex.tensorHom_zero, comp_zero, zero_comp,
        zero_add, add_zero, MonoidalCategory.tensorHom_id]
      monoidal
  comul_assoc := by
    apply three_hom_ext
    · simp only [← Category.assoc, three_comul_unit]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, three_comul_unit]
      monoidal
    · simp only [← Category.assoc, three_comul_primitive]
      simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc,
        three_comul_unit, three_comul_primitive,
        wholeTensor_add, wholeAdd_tensor, add_assoc]
      apply congrArg₂ (fun (f g : I ⟶ threeC ⊗ (threeC ⊗ threeC)) => f + g)
      · monoidal
      · apply congrArg₂ (fun (f g : I ⟶ threeC ⊗ (threeC ⊗ threeC)) => f + g)
        · monoidal
        · monoidal
    · let cube : I ⟶ I ⊗ (I ⊗ I) :=
        (λ_ I).inv ≫ I ◁ (λ_ I).inv
      let q (a b c : I ⟶ threeC) : I ⟶ threeC ⊗ (threeC ⊗ threeC) :=
        cube ≫ (a ⊗ₘ (b ⊗ₘ c))
      have hl : threeWord ≫ (threeComul ≫ threeC ◁ threeComul) =
          q threeUnit threeUnit threeWord +
            q threeUnit threePrimitive threePrimitive +
            q threeUnit threeWord threeUnit +
            q threePrimitive threeUnit threePrimitive +
            q threePrimitive threePrimitive threeUnit +
            q threeWord threeUnit threeUnit := by
        simp only [← Category.assoc, three_comul_word]
        simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
          MonoidalCategory.tensorHom_comp_whiskerLeft,
          MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
          three_comul_unit, three_comul_primitive, three_comul_word,
          wholeTensor_add, add_assoc]
        dsimp only [q, cube]
        apply congrArg₂ (fun (f g : I ⟶ threeC ⊗ (threeC ⊗ threeC)) => f + g)
        · monoidal
        ·
          apply congrArg₂ (fun (f g : I ⟶ threeC ⊗ (threeC ⊗ threeC)) => f + g)
          · monoidal
          ·
            apply congrArg₂ (fun (f g : I ⟶ threeC ⊗ (threeC ⊗ threeC)) => f + g)
            · monoidal
            ·
              apply congrArg₂ (fun (f g : I ⟶ threeC ⊗ (threeC ⊗ threeC)) => f + g)
              · monoidal
              ·
                apply congrArg₂ (fun (f g : I ⟶ threeC ⊗ (threeC ⊗ threeC)) => f + g)
                · monoidal
                · monoidal

      have hr : threeWord ≫
          (threeComul ≫ (threeComul ▷ threeC) ≫ (α_ threeC threeC threeC).hom) =
          q threeUnit threeUnit threeWord +
            q threeUnit threePrimitive threePrimitive +
            q threePrimitive threeUnit threePrimitive +
            q threeUnit threeWord threeUnit +
            q threePrimitive threePrimitive threeUnit +
            q threeWord threeUnit threeUnit := by
        simp only [← Category.assoc, three_comul_word]
        simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
          MonoidalCategory.tensorHom_comp_whiskerRight,
          MonoidalCategory.tensorHom_comp_whiskerRight_assoc,
          three_comul_unit, three_comul_primitive, three_comul_word,
          wholeAdd_tensor, add_assoc]
        dsimp only [q, cube]
        apply congrArg₂ (fun (f g : I ⟶ threeC ⊗ (threeC ⊗ threeC)) => f + g)
        · monoidal
        ·
          apply congrArg₂ (fun (f g : I ⟶ threeC ⊗ (threeC ⊗ threeC)) => f + g)
          · monoidal
          ·
            apply congrArg₂ (fun (f g : I ⟶ threeC ⊗ (threeC ⊗ threeC)) => f + g)
            · monoidal
            ·
              apply congrArg₂ (fun (f g : I ⟶ threeC ⊗ (threeC ⊗ threeC)) => f + g)
              · monoidal
              ·
                apply congrArg₂ (fun (f g : I ⟶ threeC ⊗ (threeC ⊗ threeC)) => f + g)
                · monoidal
                · monoidal

      rw [hl, hr]
      abel

private instance : IsComonHom threeUnit where
  hom_counit := three_counit_unit
  hom_comul := three_comul_unit

private def threeReduced : threeC ⟶ threeC ⊗ threeC :=
  biprod.desc 0 (biprod.desc 0
    ((λ_ I).inv ≫ (threePrimitive ⊗ₘ threePrimitive)))

private lemma three_reduced_unit : threeUnit ≫ threeReduced = 0 :=
  biprod.inl_desc _ _

private lemma three_reduced_primitive : threePrimitive ≫ threeReduced = 0 := by
  simp only [threePrimitive, threeReduced, Category.assoc,
    biprod.inr_desc, biprod.inl_desc]

private lemma three_reduced_word :
    threeWord ≫ threeReduced =
      (λ_ I).inv ≫ (threePrimitive ⊗ₘ threePrimitive) := by
  simp only [threeWord, threeReduced, Category.assoc, biprod.inr_desc]

private lemma three_left_term (t : I ⟶ threeC) :
    t ≫ ((λ_ threeC).inv ≫ (threeUnit ⊗ₘ 𝟙 threeC)) =
      (λ_ I).inv ≫ (threeUnit ⊗ₘ t) := by monoidal

private lemma three_right_term (t : I ⟶ threeC) :
    t ≫ ((ρ_ threeC).inv ≫ (𝟙 threeC ⊗ₘ threeUnit)) =
      (λ_ I).inv ≫ (t ⊗ₘ threeUnit) := by monoidal

private lemma three_canon_reduced :
    CochainComplex.canonRedComul threeUnit = threeReduced := by
  apply three_hom_ext
  · have h := (CochainComplex.canonIsRedComul threeUnit
        three_counit_unit three_comul_unit).2.2.1
    simpa only [three_reduced_unit] using h
  · have hu :
        threePrimitive ≫
          (threeCounit ≫ (λ_ I).inv ≫ (threeUnit ⊗ₘ threeUnit)) = 0 := by
      simp only [← Category.assoc, three_counit_primitive, zero_comp]
    unfold CochainComplex.canonRedComul
    change threePrimitive ≫ (threeComul -
      ((λ_ threeC).inv ≫ (threeUnit ⊗ₘ 𝟙 threeC)) -
      ((ρ_ threeC).inv ≫ (𝟙 threeC ⊗ₘ threeUnit)) +
      (threeCounit ≫ (λ_ I).inv ≫ (threeUnit ⊗ₘ threeUnit))) =
      threePrimitive ≫ threeReduced
    rw [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.comp_sub,
      three_comul_primitive, three_left_term, three_right_term, hu,
      three_reduced_primitive]
    abel
  · have hu :
        threeWord ≫
          (threeCounit ≫ (λ_ I).inv ≫ (threeUnit ⊗ₘ threeUnit)) = 0 := by
      simp only [← Category.assoc, three_counit_word, zero_comp]
    unfold CochainComplex.canonRedComul
    change threeWord ≫ (threeComul -
      ((λ_ threeC).inv ≫ (threeUnit ⊗ₘ 𝟙 threeC)) -
      ((ρ_ threeC).inv ≫ (𝟙 threeC ⊗ₘ threeUnit)) +
      (threeCounit ≫ (λ_ I).inv ≫ (threeUnit ⊗ₘ threeUnit))) =
      threeWord ≫ threeReduced
    rw [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.comp_sub,
      three_comul_word, three_left_term, three_right_term, hu,
      three_reduced_word]
    abel

private lemma threeReduced_laws : CochainComplex.IsRedComul threeUnit threeReduced := by
  rw [← three_canon_reduced]
  exact CochainComplex.canonIsRedComul threeUnit three_counit_unit three_comul_unit

private def threePrimitiveProjection : threeC ⟶ I := biprod.snd ≫ biprod.fst

private lemma three_projection_unit : threeUnit ≫ threePrimitiveProjection = 0 := by
  simp only [threeUnit, threePrimitiveProjection, ← Category.assoc, biprod.inl_snd,
    zero_comp]

private lemma three_projection_primitive :
    threePrimitive ≫ threePrimitiveProjection = 𝟙 I := by
  simp [threePrimitive, threePrimitiveProjection, Category.assoc]

private lemma three_projection_word : threeWord ≫ threePrimitiveProjection = 0 := by
  simp [threeWord, threePrimitiveProjection, Category.assoc]

private abbrev threePrimitivePoint : threeC.X 0 :=
  (threePrimitive.f 0).hom (unitCoordinate.inv.hom (1 : ℤ))

private abbrev threeWordPoint : threeC.X 0 :=
  (threeWord.f 0).hom (unitCoordinate.inv.hom (1 : ℤ))

private lemma threePrimitivePoint_nonzero : threePrimitivePoint ≠ 0 := by
  intro hzero
  have h := HomologicalComplex.congr_hom three_projection_primitive 0
  have hv := ConcreteCategory.congr_hom h (unitCoordinate.inv.hom (1 : ℤ))
  change (threePrimitiveProjection.f 0).hom threePrimitivePoint =
    unitCoordinate.inv.hom (1 : ℤ) at hv
  rw [hzero, map_zero] at hv
  have hi := congrArg unitCoordinate.hom.hom hv
  rw [map_zero] at hi
  have hc := ConcreteCategory.congr_hom unitCoordinate.inv_hom_id (1 : ℤ)
  rw [hc] at hi
  norm_num at hi

private lemma three_primitive_stage_zero :
    CochainComplex.IsInFilt threeReduced 0 0 threePrimitivePoint := by
  apply (CochainComplex.isInFilt_zero_iff threeReduced 0 threePrimitivePoint).2
  have h := HomologicalComplex.congr_hom three_reduced_primitive 0
  exact ConcreteCategory.congr_hom h (unitCoordinate.inv.hom (1 : ℤ))

private lemma three_word_detection :
    threeWord ≫ threeReduced ≫
      (threePrimitiveProjection ⊗ₘ threePrimitiveProjection) ≫ (λ_ I).hom = 𝟙 I := by
  simp only [← Category.assoc, three_reduced_word]
  simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    three_projection_primitive, MonoidalCategory.id_tensorHom_id, Category.id_comp,
    Category.comp_id, Iso.inv_hom_id]

private lemma three_word_not_stage_zero :
    ¬ CochainComplex.IsInFilt threeReduced 0 0 threeWordPoint := by
  intro hx
  have hz : (threeReduced.f 0).hom threeWordPoint = 0 :=
    (CochainComplex.isInFilt_zero_iff threeReduced 0 threeWordPoint).1 hx
  have h := HomologicalComplex.congr_hom three_word_detection 0
  have hv := ConcreteCategory.congr_hom h (unitCoordinate.inv.hom (1 : ℤ))
  change (((threePrimitiveProjection ⊗ₘ threePrimitiveProjection) ≫ (λ_ I).hom).f 0).hom
      ((threeReduced.f 0).hom threeWordPoint) = unitCoordinate.inv.hom (1 : ℤ) at hv
  rw [hz, map_zero] at hv
  have hi := congrArg unitCoordinate.hom.hom hv
  rw [map_zero] at hi
  have hc := ConcreteCategory.congr_hom unitCoordinate.inv_hom_id (1 : ℤ)
  rw [hc] at hi
  norm_num at hi

private lemma three_iterate_two_zero :
    CochainComplex.redComulPowFrom threeReduced 2 = 0 := by
  have hu : threePrimitive ≫ CochainComplex.redComulPowFrom threeReduced 1 = 0 := by
    rw [CochainComplex.redComulPowFrom_succ, ← Category.assoc,
      three_reduced_primitive, zero_comp]
  apply three_hom_ext
  · rw [CochainComplex.redComulPowFrom_succ, ← Category.assoc,
      three_reduced_unit, zero_comp, comp_zero]
  · rw [CochainComplex.redComulPowFrom_succ, ← Category.assoc,
      three_reduced_primitive, zero_comp, comp_zero]
  · rw [CochainComplex.redComulPowFrom_succ, ← Category.assoc,
      three_reduced_word]
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      hu, Category.comp_id, HomologicalComplex.zero_tensorHom, comp_zero]

private lemma three_word_stage_one :
    CochainComplex.IsInFilt threeReduced 1 0 threeWordPoint := by
  change ((CochainComplex.redComulPowFrom threeReduced 2).f 0).hom threeWordPoint = 0
  rw [three_iterate_two_zero]
  rfl

example : threePrimitivePoint ≠ 0 ∧
    CochainComplex.IsInFilt threeReduced 0 0 threePrimitivePoint :=
  ⟨threePrimitivePoint_nonzero, three_primitive_stage_zero⟩

example : CochainComplex.IsInFilt threeReduced 1 0 threeWordPoint ∧
    ¬ CochainComplex.IsInFilt threeReduced 0 0 threeWordPoint :=
  ⟨three_word_stage_one, three_word_not_stage_zero⟩

example : CochainComplex.IsInFilt threeReduced 4 0 threeWordPoint :=
  CochainComplex.IsInFilt.mono (by decide : 1 ≤ 4) three_word_stage_one

private abbrev threeQuotientProjection :
    threeC ⟶ CochainComplex.coaugCoideal threeUnit :=
  CochainComplex.coaugCoidealπ threeUnit

private def threeQuotientRead : CochainComplex.coaugCoideal threeUnit ⟶ I :=
  CochainComplex.coaugCoideal_desc threeUnit threePrimitiveProjection three_projection_unit

private lemma threeQuotientRead_projection :
    threeQuotientProjection ≫ threeQuotientRead = threePrimitiveProjection :=
  CochainComplex.coaugCoideal_π_desc threeUnit _ _

private lemma three_quotient_word_detect :
    threeWord ≫ threeQuotientProjection ≫
      CochainComplex.redComul threeUnit threeReduced threeReduced_laws ≫
      (threeQuotientRead ⊗ₘ threeQuotientRead) ≫ (λ_ I).hom = 𝟙 I := by
  have ht :
      (threeQuotientProjection ⊗ₘ threeQuotientProjection) ≫
        (threeQuotientRead ⊗ₘ threeQuotientRead) =
      threePrimitiveProjection ⊗ₘ threePrimitiveProjection := by
    simpa only [threeQuotientRead_projection] using
      MonoidalCategory.tensorHom_comp_tensorHom
        threeQuotientProjection threeQuotientProjection threeQuotientRead threeQuotientRead
  calc
    _ = threeWord ≫
        (threeQuotientProjection ≫
          CochainComplex.redComul threeUnit threeReduced threeReduced_laws) ≫
          (threeQuotientRead ⊗ₘ threeQuotientRead) ≫ (λ_ I).hom := by
      simp only [Category.assoc]
    _ = threeWord ≫
        (threeReduced ≫ (threeQuotientProjection ⊗ₘ threeQuotientProjection)) ≫
          (threeQuotientRead ⊗ₘ threeQuotientRead) ≫ (λ_ I).hom := by
      rw [CochainComplex.redComul_π]
    _ = threeWord ≫ threeReduced ≫
        (threePrimitiveProjection ⊗ₘ threePrimitiveProjection) ≫ (λ_ I).hom := by
      simp only [Category.assoc, ht]
    _ = 𝟙 I := three_word_detection

example :
    (((CochainComplex.redComul threeUnit threeReduced threeReduced_laws).f 0).hom
      ((threeQuotientProjection.f 0).hom threeWordPoint)) ≠ 0 := by
  intro hz
  have h := HomologicalComplex.congr_hom three_quotient_word_detect 0
  have hv := ConcreteCategory.congr_hom h (unitCoordinate.inv.hom (1 : ℤ))
  change (((threeQuotientRead ⊗ₘ threeQuotientRead) ≫ (λ_ I).hom).f 0).hom
      (((CochainComplex.redComul threeUnit threeReduced threeReduced_laws).f 0).hom
        ((threeQuotientProjection.f 0).hom threeWordPoint)) =
      unitCoordinate.inv.hom (1 : ℤ) at hv
  rw [hz, map_zero] at hv
  have hi := congrArg unitCoordinate.hom.hom hv
  rw [map_zero] at hi
  have hc := ConcreteCategory.congr_hom unitCoordinate.inv_hom_id (1 : ℤ)
  rw [hc] at hi
  norm_num at hi

private def threeReducedMap : threeC ⟶ A := threePrimitiveProjection ≫ secondScalar
private abbrev threeReducedCochain : HomComplex.Cochain threeC A 0 :=
  HomComplex.Cochain.ofHom threeReducedMap

private lemma threeReducedCochain_reduced :
    CochainComplex.IsReducedCochain threeUnit p₀ threeReducedCochain := by
  constructor
  · rw [← HomComplex.Cochain.ofHom_comp]
    have h : threeUnit ≫ threeReducedMap = 0 := by
      rw [threeReducedMap, ← Category.assoc, three_projection_unit, zero_comp]
    rw [h]
    exact HomComplex.Cochain.ofHom_zero _ _
  · rw [← HomComplex.Cochain.ofHom_comp]
    have hs : secondScalar ≫ p₀ = 0 := by
      rw [p₀_eq_fst]
      exact prod.lift_fst _ _
    have h : threeReducedMap ≫ p₀ = 0 := by
      rw [threeReducedMap, Category.assoc, hs, comp_zero]
    rw [h]
    exact HomComplex.Cochain.ofHom_zero _ _

private lemma threeReducedCochain_nonzero : threeReducedCochain ≠ 0 := by
  intro hz
  have hm : threePrimitive ≫ threeReducedMap ≫ p₁ = (2 : ℤ) • 𝟙 I := by
    rw [threeReducedMap, ← Category.assoc, three_projection_primitive, Category.id_comp,
      p₁_eq_snd]
    exact prod.lift_snd _ _
  have he := HomComplex.Cochain.congr_v hz 0 0 rfl
  have hv := ConcreteCategory.congr_hom
    (congrArg (fun f : threeC.X 0 ⟶ A.X 0 =>
      threePrimitive.f 0 ≫ f ≫ p₁.f 0) he) (unitCoordinate.inv.hom (1 : ℤ))
  change ((threePrimitive ≫ threeReducedMap ≫ p₁).f 0).hom
      (unitCoordinate.inv.hom (1 : ℤ)) = 0 at hv
  rw [hm] at hv
  have hi := congrArg unitCoordinate.hom.hom hv
  change unitCoordinate.hom.hom (2 • unitCoordinate.inv.hom (1 : ℤ)) = 0 at hi
  rw [map_smul] at hi
  have hc := ConcreteCategory.congr_hom unitCoordinate.inv_hom_id (1 : ℤ)
  rw [hc] at hi
  norm_num at hi

example : threeReducedCochain ≠ 0 :=
  threeReducedCochain_nonzero

example :
    ((CochainComplex.reducedConvPow threeReducedCochain 2).2.v 0 0 rfl).hom
      threeWordPoint = 0 :=
  CochainComplex.reducedConvPow_vanish_of_mem
    threeReduced_laws threeReducedCochain_reduced 1 rfl threeWordPoint three_word_stage_one

example :
    ((CochainComplex.reducedConvPow threeReducedCochain 5).2.v 0 0 rfl).hom
      threeWordPoint = 0 :=
  CochainComplex.reducedConvPow_vanish_of_mem_of_le
    threeReduced_laws threeReducedCochain_reduced
    (by decide : 1 ≤ 4) rfl threeWordPoint three_word_stage_one


private lemma unit_reduced_zero :
    CochainComplex.canonRedComul (𝟙 I) = 0 := by
  change (λ_ I).inv - ((λ_ I).inv ≫ (𝟙 I ⊗ₘ 𝟙 I)) -
      ((ρ_ I).inv ≫ (𝟙 I ⊗ₘ 𝟙 I)) +
      ((𝟙 I) ≫ (λ_ I).inv ≫ (𝟙 I ⊗ₘ 𝟙 I)) = 0
  simp only [MonoidalCategory.id_tensorHom_id, Category.comp_id, Category.id_comp]
  have hu : (ρ_ I).inv = (λ_ I).inv := by monoidal_coherence
  rw [hu]
  abel

example : CochainComplex.canonRedComul (𝟙 I) = 0 :=
  unit_reduced_zero

example :
    CochainComplex.IsConilpotent (𝟙 I) (CochainComplex.canonRedComul (𝟙 I)) := by
  refine ⟨CochainComplex.canonIsRedComul (𝟙 I) ?_ ?_, ?_⟩
  · change (𝟙 I) ≫ (𝟙 I) = 𝟙 I
    exact Category.id_comp _
  · change (𝟙 I) ≫ (λ_ I).inv = (λ_ I).inv ≫ (𝟙 I ⊗ₘ 𝟙 I)
    simp only [Category.id_comp, MonoidalCategory.id_tensorHom_id, Category.comp_id]
  · intro i x
    refine ⟨0, ?_⟩
    apply (CochainComplex.isInFilt_zero_iff _ i x).2
    rw [unit_reduced_zero]
    rfl

example : CochainComplex.IsConilpotent threeUnit threeReduced := by
  refine ⟨threeReduced_laws, ?_⟩
  intro i x
  refine ⟨1, ?_⟩
  change ((CochainComplex.redComulPowFrom threeReduced 2).f i) x = 0
  rw [three_iterate_two_zero]
  rfl

end LengthTwoCoradical


section OddTensorDifferential

private abbrev oddTensor : H := HomologicalComplex.tensorObj primitiveU E

private def oddTensorReadComponent (p q : ℤ) (_h : p + q = -1) :
    primitiveU.X p ⊗ E.X q ⟶ Z :=
  if hp : p = -1 then
    ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) (-1) Z p hp).hom ⊗ₘ
      (𝟙 Z)) ≫ (λ_ Z).hom
  else 0

private def oddTensorRead : oddTensor.X (-1) ⟶ Z :=
  HomologicalComplex.mapBifunctorDesc
    (K₁ := primitiveU) (K₂ := E) (F := MonoidalCategory.curriedTensor M)
    (c := ComplexShape.up ℤ) oddTensorReadComponent

private lemma oddTensorRead_last :
    ιTensorObj primitiveU E (-1) 0 (-1) rfl ≫ oddTensorRead =
      (primitiveUCoordinate.hom ⊗ₘ 𝟙 Z) ≫ (λ_ Z).hom := by
  rw [oddTensorRead, HomologicalComplex.ι_mapBifunctorDesc]
  simp only [oddTensorReadComponent, dite_eq_left rfl]
  rfl

private abbrev oddTensorVector : oddTensor.X (-2) :=
  (ιTensorObj primitiveU E (-1) (-1) (-2) rfl).hom
    (primitiveUCoordinate.inv.hom (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))

private lemma oddTensor_morphism_value :
    (ιTensorObj primitiveU E (-1) (-1) (-2) rfl ≫
      oddTensor.d (-2) (-1)) ≫ oddTensorRead =
      -((𝟙 (primitiveU.X (-1)) ⊗ₘ twice) ≫
        (primitiveUCoordinate.hom ⊗ₘ 𝟙 Z) ≫ (λ_ Z).hom) := by
  have h := HomologicalComplex.ιTensorObj_comp_d_up_int
    primitiveU E (-1) (-1) (-2) rfl
  have hzero : primitiveU.d (-1) 0 = 0 := rfl
  rw [hzero, step_value, MonoidalPreadditive.zero_tensor, zero_comp, zero_add] at h
  have hs : (-1 : ℤ).negOnePow = (-1 : ℤˣ) := by norm_num
  rw [hs, Units.neg_smul, one_smul] at h
  rw [h, Preadditive.neg_comp, Category.assoc, oddTensorRead_last]

private lemma oddTensor_differential_coordinate :
    oddTensorRead.hom ((oddTensor.d (-2) (-1)).hom oddTensorVector) = -2 := by
  have h := ConcreteCategory.congr_hom oddTensor_morphism_value
    (primitiveUCoordinate.inv.hom (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))
  change oddTensorRead.hom ((oddTensor.d (-2) (-1)).hom oddTensorVector) =
    -((TensorProduct.lid ℤ ℤ)
      ((TensorProduct.map primitiveUCoordinate.hom.hom (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
        ((TensorProduct.map
          (LinearMap.id : primitiveU.X (-1) →ₗ[ℤ] primitiveU.X (-1)) twice.hom)
          (primitiveUCoordinate.inv.hom (1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))))) at h
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.lid_tmul] at h
  have hu : primitiveUCoordinate.hom.hom
      (primitiveUCoordinate.inv.hom (1 : ℤ)) = 1 :=
    ConcreteCategory.congr_hom primitiveUCoordinate.inv_hom_id (1 : ℤ)
  simpa only [hu, LinearMap.id_apply, twice, LinearMap.smul_apply,
    smul_eq_mul, one_mul, mul_one] using h

example : oddTensorRead.hom
    ((oddTensor.d (-2) (-1)).hom oddTensorVector) = -2 :=
  oddTensor_differential_coordinate

example : oddTensorRead.hom
    ((oddTensor.d (-2) (-1)).hom oddTensorVector) ≠ 2 := by
  rw [oddTensor_differential_coordinate]
  norm_num

example :
    HomComplex.Cochain.diff oddTensor =
      HomComplex.Cochain.tensor (HomComplex.Cochain.diff primitiveU)
          (HomComplex.Cochain.ofHom (𝟙 E)) +
        HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 primitiveU))
          (HomComplex.Cochain.diff E) :=
  CochainComplex.diff_tensorObj primitiveU E

end OddTensorDifferential

namespace OrderedThreeLetter

/- The seven substring words are 1,x,y,z,xy,yz,xyz. Their coproduct is
deconcatenation, so the second reduced iterate of xyz is x⊗y⊗z. -/
private abbrev summands : Fin 7 → H := fun _ => I
private abbrev W : H := biproduct summands
private abbrev inclusion (i : Fin 7) : I ⟶ W := biproduct.ι summands i
private abbrev coordinate (i : Fin 7) : W ⟶ I := biproduct.π summands i
private abbrev η : I ⟶ W := inclusion 0
private abbrev ε : W ⟶ I := coordinate 0

@[reassoc (attr := simp)]
private lemma inclusion_coordinate (i j : Fin 7) :
    inclusion i ≫ coordinate j = if i = j then 𝟙 I else 0 := by
  by_cases h : i = j
  · subst j
    simp only [if_pos rfl]
    exact biproduct.ι_π_self summands i
  · simp only [if_neg h]
    exact biproduct.ι_π_ne summands h

private def pair (i j : Fin 7) : I ⟶ W ⊗ W :=
  (λ_ I).inv ≫ (inclusion i ⊗ₘ inclusion j)

private def reducedCase (i : Fin 7) : I ⟶ W ⊗ W :=
  if i = 4 then pair 1 2 else if i = 5 then pair 2 3 else
    if i = 6 then pair 1 5 + pair 4 3 else 0

private def comulCase (i : Fin 7) : I ⟶ W ⊗ W :=
  if i = 0 then pair 0 0 else pair 0 i + reducedCase i + pair i 0

private def δ : W ⟶ W ⊗ W := biproduct.desc (f := summands) comulCase
private def b : W ⟶ W ⊗ W := biproduct.desc (f := summands) reducedCase

@[reassoc (attr := simp)]
private lemma inclusion_comul (i : Fin 7) : inclusion i ≫ δ = comulCase i :=
  biproduct.ι_desc (f := summands) comulCase i

@[reassoc (attr := simp)]
private lemma inclusion_reduced (i : Fin 7) : inclusion i ≫ b = reducedCase i :=
  biproduct.ι_desc (f := summands) reducedCase i

@[reassoc]
private lemma pair_comul_left (i j : Fin 7) :
    pair i j ≫ W ◁ δ = (λ_ I).inv ≫ (inclusion i ⊗ₘ comulCase j) := by
  dsimp only [pair]
  rw [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft, inclusion_comul]

@[reassoc]
private lemma pair_comul_right (i j : Fin 7) :
    pair i j ≫ δ ▷ W = (λ_ I).inv ≫ (comulCase i ⊗ₘ inclusion j) := by
  dsimp only [pair]
  rw [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerRight, inclusion_comul]

private def triple (i j k : Fin 7) : I ⟶ W ⊗ (W ⊗ W) :=
  (λ_ I).inv ≫ I ◁ (λ_ I).inv ≫
    (inclusion i ⊗ₘ (inclusion j ⊗ₘ inclusion k))

private lemma pair_triple_left (i j k : Fin 7) :
    (λ_ I).inv ≫ (pair i j ⊗ₘ inclusion k) ≫ (α_ W W W).hom = triple i j k := by
  dsimp only [pair, triple]
  monoidal

private lemma pair_triple_right (i j k : Fin 7) :
    (λ_ I).inv ≫ (inclusion i ⊗ₘ pair j k) = triple i j k := by
  dsimp only [pair, triple]
  monoidal

private instance : ComonObj W where
  counit := ε
  comul := δ
  counit_comul := by
    apply biproduct.hom_ext' (f := summands)
    intro i
    change inclusion i ≫ (δ ≫ ε ▷ W) = inclusion i ≫ (λ_ W).inv
    fin_cases i <;>
      simp only [← Category.assoc, inclusion_comul] <;>
      simp [comulCase, reducedCase, pair, ε, Category.assoc,
        Preadditive.add_comp, MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, inclusion_coordinate,
        HomologicalComplex.zero_tensorHom, MonoidalCategory.id_tensorHom] <;> monoidal
  comul_counit := by
    apply biproduct.hom_ext' (f := summands)
    intro i
    change inclusion i ≫ (δ ≫ W ◁ ε) = inclusion i ≫ (ρ_ W).inv
    fin_cases i <;>
      simp only [← Category.assoc, inclusion_comul] <;>
      simp [comulCase, reducedCase, pair, ε, Category.assoc,
        Preadditive.add_comp, MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc, inclusion_coordinate,
        HomologicalComplex.tensorHom_zero, MonoidalCategory.tensorHom_id] <;> monoidal
  comul_assoc := by
    apply biproduct.hom_ext' (f := summands)
    intro i
    change inclusion i ≫ (δ ≫ W ◁ δ) =
      inclusion i ≫ (δ ≫ δ ▷ W ≫ (α_ W W W).hom)
    fin_cases i <;>
      simp only [← Category.assoc, inclusion_comul] <;>
      simp [comulCase, reducedCase, Category.assoc,
        Preadditive.add_comp, Preadditive.comp_add,
        pair_comul_left, pair_comul_right_assoc,
        wholeTensor_add, wholeAdd_tensor,
        HomologicalComplex.tensorHom_zero, HomologicalComplex.zero_tensorHom,
        pair_triple_left, pair_triple_right] <;> abel

private lemma unit_counit : η ≫ ε = 𝟙 I := by
  simp only [η, ε, inclusion_coordinate, if_pos rfl]

private lemma unit_comul : η ≫ δ = (λ_ I).inv ≫ (η ⊗ₘ η) := by
  simp only [η, inclusion_comul, comulCase, if_pos rfl, pair]

private instance : IsComonHom η where
  hom_counit := unit_counit
  hom_comul := unit_comul

@[reassoc]
private lemma inclusion_left (i : Fin 7) :
    inclusion i ≫ (λ_ W).inv ≫ (η ⊗ₘ 𝟙 W) = pair 0 i := by
  dsimp only [pair, η]
  monoidal

@[reassoc]
private lemma inclusion_right (i : Fin 7) :
    inclusion i ≫ (ρ_ W).inv ≫ (𝟙 W ⊗ₘ η) = pair i 0 := by
  dsimp only [pair, η]
  monoidal

private lemma canonical_reduced : CochainComplex.canonRedComul η = b := by
  change δ - ((λ_ W).inv ≫ (η ⊗ₘ 𝟙 W)) -
    ((ρ_ W).inv ≫ (𝟙 W ⊗ₘ η)) +
    (ε ≫ (λ_ I).inv ≫ (η ⊗ₘ η)) = b
  apply biproduct.hom_ext' (f := summands)
  intro i
  change inclusion i ≫ _ = inclusion i ≫ b
  fin_cases i <;>
    simp only [Preadditive.comp_add, Preadditive.comp_sub,
      inclusion_comul, inclusion_reduced, inclusion_left, inclusion_right] <;>
    simp [comulCase, reducedCase, ε, η, pair, Category.assoc,
      inclusion_coordinate] <;> abel

private lemma reduced_laws : CochainComplex.IsRedComul η b := by
  rw [← canonical_reduced]
  exact CochainComplex.canonIsRedComul η unit_counit unit_comul

private abbrev Q : H := CochainComplex.coaugCoideal η
private abbrev π : W ⟶ Q := CochainComplex.coaugCoidealπ η
private abbrev ρ : Q ⟶ Q ⊗ Q := CochainComplex.redComul η b reduced_laws
private abbrev wordClass (i : Fin 7) : I ⟶ Q := inclusion i ≫ π

private def wordRead (i : Fin 6) : Q ⟶ I :=
  CochainComplex.coaugCoideal_desc η (coordinate i.succ) (by
    simp [η, inclusion_coordinate])

@[reassoc (attr := simp)]
private lemma wordClass_read (i : Fin 7) (j : Fin 6) :
    wordClass i ≫ wordRead j = if i = j.succ then 𝟙 I else 0 := by
  dsimp only [wordClass, wordRead]
  rw [Category.assoc, CochainComplex.coaugCoideal_π_desc]
  exact inclusion_coordinate i j.succ

private def quotientPair (i j : Fin 7) : I ⟶ Q ⊗ Q :=
  (λ_ I).inv ≫ (wordClass i ⊗ₘ wordClass j)

private def quotientCase (i : Fin 7) : I ⟶ Q ⊗ Q :=
  if i = 4 then quotientPair 1 2 else if i = 5 then quotientPair 2 3 else
    if i = 6 then quotientPair 1 5 + quotientPair 4 3 else 0

private lemma pair_projection (i j : Fin 7) :
    pair i j ≫ (π ⊗ₘ π) = quotientPair i j := by
  dsimp only [pair, quotientPair, wordClass]
  rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]

@[reassoc]
private lemma wordClass_comul (i : Fin 7) : wordClass i ≫ ρ = quotientCase i := by
  dsimp only [wordClass, ρ]
  rw [Category.assoc, CochainComplex.redComul_π, ← Category.assoc, inclusion_reduced]
  fin_cases i <;> simp [reducedCase, quotientCase, Preadditive.add_comp, pair_projection]

private lemma wordClass_power_one (i : Fin 7) :
    wordClass i ≫ CochainComplex.redComulPowFrom ρ 1 =
      quotientCase i ≫ ((λ_ Q).inv ⊗ₘ 𝟙 Q) := by
  change wordClass i ≫ (ρ ≫ ((λ_ Q).inv ⊗ₘ 𝟙 Q)) = _
  rw [← Category.assoc, wordClass_comul]

private def powerTriple (i j k : Fin 7) :
    I ⟶ tensorPowObj Q 3 :=
  (λ_ I).inv ≫
    (((λ_ I).inv ≫ ((wordClass i ≫ (λ_ Q).inv) ⊗ₘ wordClass j)) ⊗ₘ wordClass k)

/-- This second iterate is computed before any block-splitting comparison is used. -/
private lemma wordClass_power_two :
    wordClass 6 ≫ CochainComplex.redComulPowFrom ρ 2 = powerTriple 1 2 3 := by
  change wordClass 6 ≫
    (ρ ≫ (CochainComplex.redComulPowFrom ρ 1 ⊗ₘ 𝟙 Q)) = _
  rw [← Category.assoc, wordClass_comul]
  simp [quotientCase, quotientPair, powerTriple, Category.assoc,
    Preadditive.add_comp, MonoidalCategory.tensorHom_comp_tensorHom,
    wordClass_power_one, HomologicalComplex.zero_tensorHom]

private def wholeRead (i j k : Fin 6) : tensorPowObj Q 3 ⟶ I :=
  (((λ_ Q).hom ⊗ₘ 𝟙 Q) ⊗ₘ 𝟙 Q) ≫
    ((wordRead i ⊗ₘ wordRead j) ⊗ₘ wordRead k) ≫
    (λ_ I).hom ▷ I ≫ (λ_ I).hom

private lemma powerTriple_wholeRead (i j k : Fin 7) (a b c : Fin 6) :
    powerTriple i j k ≫ wholeRead a b c =
      (λ_ I).inv ≫
        (((λ_ I).inv ≫ ((wordClass i ≫ wordRead a) ⊗ₘ
          (wordClass j ≫ wordRead b))) ⊗ₘ (wordClass k ≫ wordRead c)) ≫
        (λ_ I).hom ▷ I ≫ (λ_ I).hom := by
  dsimp only [powerTriple, wholeRead]
  monoidal

private lemma second_iterate_read :
    wordClass 6 ≫ CochainComplex.redComulPowFrom ρ 2 ≫ wholeRead 0 1 2 = 𝟙 I := by
  rw [← Category.assoc, wordClass_power_two, powerTriple_wholeRead]
  simp [wordClass_read] <;> monoidal

private lemma second_iterate_transposed :
    wordClass 6 ≫ CochainComplex.redComulPowFrom ρ 2 ≫ wholeRead 1 0 2 = 0 := by
  rw [← Category.assoc, wordClass_power_two, powerTriple_wholeRead]
  simp [wordClass_read, HomologicalComplex.zero_tensorHom, HomologicalComplex.tensorHom_zero]

private abbrev secondPoint : (tensorPowObj Q 3).X 0 :=
  ((wordClass 6 ≫ CochainComplex.redComulPowFrom ρ 2).f 0).hom
    (unitCoordinate.inv.hom (1 : ℤ))

private lemma secondPoint_nonzero : secondPoint ≠ 0 := by
  intro hz
  have h := HomologicalComplex.congr_hom second_iterate_read 0
  have hv := ConcreteCategory.congr_hom h (unitCoordinate.inv.hom (1 : ℤ))
  change ((wholeRead 0 1 2).f 0).hom secondPoint =
    unitCoordinate.inv.hom (1 : ℤ) at hv
  rw [hz, map_zero] at hv
  have hi := congrArg unitCoordinate.hom.hom hv
  rw [map_zero] at hi
  have hc := ConcreteCategory.congr_hom unitCoordinate.inv_hom_id (1 : ℤ)
  rw [hc] at hi
  norm_num at hi

private def blockRead (i j k : Fin 6) :
    tensorPowObj Q 1 ⊗ tensorPowObj Q 2 ⟶ I :=
  (((λ_ Q).hom ≫ wordRead i) ⊗ₘ
    (((λ_ Q).hom ⊗ₘ 𝟙 Q) ≫ (wordRead j ⊗ₘ wordRead k) ≫ (λ_ I).hom)) ≫
    (λ_ I).hom

private lemma quotientPair_read (i j : Fin 7) (a b : Fin 6) :
    quotientPair i j ≫ (wordRead a ⊗ₘ wordRead b) ≫ (λ_ I).hom =
      (λ_ I).inv ≫ ((wordClass i ≫ wordRead a) ⊗ₘ
        (wordClass j ≫ wordRead b)) ≫ (λ_ I).hom := by
  dsimp only [quotientPair]
  monoidal

private lemma quotientPair_blockRead (i j : Fin 7) (a b c : Fin 6) :
    quotientPair i j ≫
        (CochainComplex.redComulPowFrom ρ 0 ⊗ₘ CochainComplex.redComulPowFrom ρ 1) ≫
        blockRead a b c =
      (λ_ I).inv ≫ ((wordClass i ≫ wordRead a) ⊗ₘ
        (wordClass j ≫ ρ ≫ (wordRead b ⊗ₘ wordRead c) ≫ (λ_ I).hom)) ≫
        (λ_ I).hom := by
  change quotientPair i j ≫
    ((λ_ Q).inv ⊗ₘ (ρ ≫ ((λ_ Q).inv ⊗ₘ 𝟙 Q))) ≫ blockRead a b c = _
  dsimp only [quotientPair, blockRead]
  monoidal

private lemma block_right_read :
    wordClass 6 ≫ ρ ≫
        (CochainComplex.redComulPowFrom ρ 0 ⊗ₘ CochainComplex.redComulPowFrom ρ 1) ≫
        blockRead 0 1 2 = 𝟙 I := by
  simp [wordClass_comul_assoc, quotientCase, Preadditive.add_comp,
    quotientPair_blockRead, quotientPair_read, wordClass_read,
    HomologicalComplex.zero_tensorHom, HomologicalComplex.tensorHom_zero, Category.assoc]

private lemma block_right_transposed :
    wordClass 6 ≫ ρ ≫
        (CochainComplex.redComulPowFrom ρ 0 ⊗ₘ CochainComplex.redComulPowFrom ρ 1) ≫
        blockRead 1 0 2 = 0 := by
  simp [wordClass_comul_assoc, quotientCase, Preadditive.add_comp,
    quotientPair_blockRead, quotientPair_read, wordClass_read,
    HomologicalComplex.zero_tensorHom, HomologicalComplex.tensorHom_zero, Category.assoc]

private lemma split_read :
    wordClass 6 ≫ CochainComplex.redComulPowFrom ρ 2 ≫
        (tensorPowAddIso Q 1 2).hom ≫ blockRead 0 1 2 = 𝟙 I := by
  have hs := CochainComplex.redComulPowFrom_split_redComul η b reduced_laws 0 1
  change CochainComplex.redComulPowFrom ρ 2 ≫
    (tensorPowAddIso Q 1 2).hom =
    ρ ≫ (CochainComplex.redComulPowFrom ρ 0 ⊗ₘ
      CochainComplex.redComulPowFrom ρ 1) at hs
  calc
    _ = wordClass 6 ≫ (CochainComplex.redComulPowFrom ρ 2 ≫
        (tensorPowAddIso Q 1 2).hom) ≫ blockRead 0 1 2 := by
      simp only [Category.assoc]
    _ = wordClass 6 ≫ (ρ ≫ (CochainComplex.redComulPowFrom ρ 0 ⊗ₘ
        CochainComplex.redComulPowFrom ρ 1)) ≫ blockRead 0 1 2 := by rw [hs]
    _ = 𝟙 I := by simpa only [Category.assoc] using block_right_read

private lemma split_transposed :
    wordClass 6 ≫ CochainComplex.redComulPowFrom ρ 2 ≫
        (tensorPowAddIso Q 1 2).hom ≫ blockRead 1 0 2 = 0 := by
  have hs := CochainComplex.redComulPowFrom_split_redComul η b reduced_laws 0 1
  change CochainComplex.redComulPowFrom ρ 2 ≫
    (tensorPowAddIso Q 1 2).hom =
    ρ ≫ (CochainComplex.redComulPowFrom ρ 0 ⊗ₘ
      CochainComplex.redComulPowFrom ρ 1) at hs
  calc
    _ = wordClass 6 ≫ (CochainComplex.redComulPowFrom ρ 2 ≫
        (tensorPowAddIso Q 1 2).hom) ≫ blockRead 1 0 2 := by
      simp only [Category.assoc]
    _ = wordClass 6 ≫ (ρ ≫ (CochainComplex.redComulPowFrom ρ 0 ⊗ₘ
        CochainComplex.redComulPowFrom ρ 1)) ≫ blockRead 1 0 2 := by rw [hs]
    _ = 0 := by simpa only [Category.assoc] using block_right_transposed

/-- The second reduced iterate of xyz is nonzero; its xyz and yxz coordinates are 1 and 0. -/
example : secondPoint ≠ 0 ∧
    unitCoordinate.hom.hom (((wholeRead 0 1 2).f 0).hom secondPoint) = 1 ∧
    unitCoordinate.hom.hom (((wholeRead 1 0 2).f 0).hom secondPoint) = 0 := by
  refine ⟨secondPoint_nonzero, ?_, ?_⟩
  · have h := ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom second_iterate_read 0) (unitCoordinate.inv.hom (1 : ℤ))
    change ((wholeRead 0 1 2).f 0).hom secondPoint = unitCoordinate.inv.hom (1 : ℤ) at h
    rw [h]
    exact ConcreteCategory.congr_hom unitCoordinate.inv_hom_id (1 : ℤ)
  · have h := ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom second_iterate_transposed 0) (unitCoordinate.inv.hom (1 : ℤ))
    change ((wholeRead 1 0 2).f 0).hom secondPoint = 0 at h
    rw [h, map_zero]

/-- The (1,2) block comparison has xyz coordinate 1 and yxz coordinate 0. -/
example : unitCoordinate.hom.hom (((blockRead 0 1 2).f 0).hom
      (((tensorPowAddIso Q 1 2).hom.f 0).hom secondPoint)) = 1 ∧
    unitCoordinate.hom.hom (((blockRead 1 0 2).f 0).hom
      (((tensorPowAddIso Q 1 2).hom.f 0).hom secondPoint)) = 0 := by
  constructor
  · have h := ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom split_read 0) (unitCoordinate.inv.hom (1 : ℤ))
    change ((blockRead 0 1 2).f 0).hom
      (((tensorPowAddIso Q 1 2).hom.f 0).hom secondPoint) =
      unitCoordinate.inv.hom (1 : ℤ) at h
    rw [h]
    exact ConcreteCategory.congr_hom unitCoordinate.inv_hom_id (1 : ℤ)
  · have h := ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom split_transposed 0) (unitCoordinate.inv.hom (1 : ℤ))
    change ((blockRead 1 0 2).f 0).hom
      (((tensorPowAddIso Q 1 2).hom.f 0).hom secondPoint) = 0 at h
    rw [h, map_zero]

end OrderedThreeLetter

end MathlibExtTest.ReducedTwistingHom
