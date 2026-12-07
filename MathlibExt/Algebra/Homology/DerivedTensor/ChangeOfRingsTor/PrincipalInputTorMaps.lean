/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.PrincipalInputMaps
public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.PrincipalComparison

/-!
# Input maps in principal first Tor

The actual presentation comparison with components `(u₀,u₁)` acts on
first Tor by multiplication by `u₁` in the coefficient annihilator.
The calculation follows its mapped chain map through cycles and the
existing principal projective-resolution comparison.

For `a=b*c`, quotient reduction therefore multiplies the Tor class by
`c`, while quotient inclusion preserves its coefficient representative.
The same calculation computes the ordinary left-tensor convention of the
change-of-rings abutment through the existing tensor braiding comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite

namespace ModuleCat.DerivedTensor.Principal

variable (R : Type u) [CommRing R]

private lemma oppositeInputSquare (a b u₀ u₁ : R) (h : u₀ * a = b * u₁) :
    (op b : Rᵐᵒᵖ) * op u₁ = op u₀ * op a := by
  apply MulOpposite.unop_injective
  change u₁ * b = a * u₀
  exact (mul_comm u₁ b).trans (h.symm.trans (mul_comm u₀ a))

/-- The degree-one presentation scalar restricts to the actual annihilator. -/
def annihilatorInputMap (a b u₀ u₁ : R) (h : u₀ * a = b * u₁)
    (N : ModuleCat.{u} Rᵐᵒᵖ) : annihilator R a N ⟶ annihilator R b N :=
  ModuleCat.ofHom
    ((annihilatorι R a N ≫ scalarMap R u₁ N).hom.codRestrict _ (fun x => by
      change (op b : Rᵐᵒᵖ) • ((op u₁ : Rᵐᵒᵖ) • x.val) = 0
      rw [← mul_smul, oppositeInputSquare R a b u₀ u₁ h, mul_smul]
      have hx : (op a : Rᵐᵒᵖ) • x.val = 0 := x.property
      rw [hx, smul_zero]))

/-- The map preserves the actual scalar-kernel inclusion. -/
@[reassoc]
lemma annihilatorInputMap_ι (a b u₀ u₁ : R) (h : u₀ * a = b * u₁)
    (N : ModuleCat.{u} Rᵐᵒᵖ) :
    annihilatorInputMap R a b u₀ u₁ h N ≫ annihilatorι R b N =
      annihilatorι R a N ≫ scalarMap R u₁ N := rfl

@[simp]
lemma annihilatorInputMap_val (a b u₀ u₁ : R) (h : u₀ * a = b * u₁)
    (N : ModuleCat.{u} Rᵐᵒᵖ) (x : annihilator R a N) :
    ((annihilatorInputMap R a b u₀ u₁ h N).hom x).val =
      (op u₁ : Rᵐᵒᵖ) • x.val := rfl

/-- The same input map commutes with every actual coefficient morphism. -/
@[reassoc]
lemma annihilatorInputMap_coefficient_naturality (a b u₀ u₁ : R)
    (h : u₀ * a = b * u₁) {N N' : ModuleCat.{u} Rᵐᵒᵖ} (g : N ⟶ N') :
    annihilatorInputMap R a b u₀ u₁ h N ≫ annihilatorMap R b g =
      annihilatorMap R a g ≫ annihilatorInputMap R a b u₀ u₁ h N' := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact g.hom.map_smul (op u₁) x.val

/-- Tensor the actual presentation comparison, preserving the factor order. -/
def tensorInputComplexMap (a b : R) (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (u₀ u₁ : R) (h : u₀ * a = b * u₁) (N : ModuleCat.{u} Rᵐᵒᵖ) :
    tensorComplex R a ha N ⟶ tensorComplex R b hb N :=
  (((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).flip.obj N).
    mapHomologicalComplex (.down ℕ)).map
      (presentationInputComplexMap R a b ha hb u₀ u₁ h)

/-- The degree-one tensor map is the actual degree-one presentation map under the
native module tensor functor. -/
@[simp]
lemma tensorInputComplexMap_f_one (a b : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (u₀ u₁ : R) (h : u₀ * a = b * u₁)
    (N : ModuleCat.{u} Rᵐᵒᵖ) :
    (tensorInputComplexMap R a b ha hb u₀ u₁ h N).f 1 =
      ((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).flip.obj N).map
        (ModuleCat.RegularElement.leftMultiplication.{u, u} R u₁) := rfl

/-- The tensor-unit coordinate reads degree one as multiplication by the
specified scalar, not by the degree-zero quotient scalar. -/
@[reassoc]
lemma tensorInputComplexMap_termIso (a b : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (u₀ u₁ : R) (h : u₀ * a = b * u₁)
    (N : ModuleCat.{u} Rᵐᵒᵖ) :
    (tensorInputComplexMap R a b ha hb u₀ u₁ h N).f 1 ≫
        (tensorTermIso R b hb N).hom =
      (tensorTermIso R a ha N).hom ≫ scalarMap R u₁ N := by
  rw [tensorInputComplexMap_f_one, leftMultiplication_eq_scalar]
  simp only [Functor.map_smul, Functor.map_id, scalarMap,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

private lemma cyclesHomologyIso_input_inv_naturality (a b : R)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) (u₀ u₁ : R)
    (h : u₀ * a = b * u₁) (N : ModuleCat.{u} Rᵐᵒᵖ) :
    HomologicalComplex.homologyMap (tensorInputComplexMap R a b ha hb u₀ u₁ h N) 1 ≫
        (cyclesHomologyIso R b hb N).inv =
      (cyclesHomologyIso R a ha N).inv ≫
        HomologicalComplex.cyclesMap (tensorInputComplexMap R a b ha hb u₀ u₁ h N) 1 := by
  apply (cancel_mono (cyclesHomologyIso R b hb N).hom).1
  change (_ ≫ _) ≫ (tensorComplex R b hb N).homologyπ 1 =
    (_ ≫ _) ≫ (tensorComplex R b hb N).homologyπ 1
  rw [Category.assoc, (cyclesHomologyIso R b hb N).inv_hom_id,
    Category.comp_id, Category.assoc, ← HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, (cyclesHomologyIso R a ha N).inv_hom_id, Category.id_comp]

/-- The actual cycles coordinate preserves the mapped degree-one representative. -/
@[reassoc]
lemma cyclesAnnihilatorIso_input_naturality (a b : R)
    (ha : IsLeftRegular a) (hb : IsLeftRegular b) (u₀ u₁ : R)
    (h : u₀ * a = b * u₁) (N : ModuleCat.{u} Rᵐᵒᵖ) :
    HomologicalComplex.cyclesMap (tensorInputComplexMap R a b ha hb u₀ u₁ h N) 1 ≫
        (cyclesAnnihilatorIso R b hb N).hom =
      (cyclesAnnihilatorIso R a ha N).hom ≫ annihilatorInputMap R a b u₀ u₁ h N := by
  apply (cancel_mono (annihilatorι R b N)).1
  change (_ ≫ cyclesToAnnihilator R b hb N) ≫ _ =
    (cyclesToAnnihilator R a ha N ≫ annihilatorInputMap R a b u₀ u₁ h N) ≫ _
  rw [Category.assoc, cyclesToAnnihilator_ι, Category.assoc,
    annihilatorInputMap_ι, ← Category.assoc, cyclesToAnnihilator_ι,
    ← Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc,
    tensorInputComplexMap_termIso, ← Category.assoc]

/-- First Tor of the actual quotient map is multiplication by the degree-one
presentation scalar in the existing principal comparison. -/
@[reassoc]
lemma torOneIso_input_naturality (a b : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (u₀ u₁ : R) (h : u₀ * a = b * u₁)
    (N : ModuleCat.{u} Rᵐᵒᵖ) :
    ((((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).leftDerivedBifunctor 1).map
        (quotientInputMap R a b u₀ u₁ h)).app N) ≫ (torOneIso R b hb N).hom =
      (torOneIso R a ha N).hom ≫ annihilatorInputMap R a b u₀ u₁ h N := by
  let φ := presentationInputHom R a b ha hb u₀ u₁ h
  let H := (curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).flip.obj N
  have hφ : φ.hom.f 0 ≫ (resolution R b hb).π.f 0 =
      (resolution R a ha).π.f 0 ≫ quotientInputMap R a b u₀ u₁ h := by
    simpa only [ChainComplex.single₀_map_f_zero] using φ.hom_f_zero_comp_π_f_zero
  have h₁ := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (quotientInputMap R a b u₀ u₁ h) (resolution R a ha) (resolution R b hb)
    φ.hom hφ H 1
  change (H.leftDerived 1).map (quotientInputMap R a b u₀ u₁ h) ≫
      ((resolution R b hb).isoLeftDerivedObj H 1).hom =
    ((resolution R a ha).isoLeftDerivedObj H 1).hom ≫
      HomologicalComplex.homologyMap (tensorInputComplexMap R a b ha hb u₀ u₁ h N) 1 at h₁
  have h₂ := cyclesHomologyIso_input_inv_naturality R a b ha hb u₀ u₁ h N
  have h₃ := cyclesAnnihilatorIso_input_naturality R a b ha hb u₀ u₁ h N
  change (H.leftDerived 1).map (quotientInputMap R a b u₀ u₁ h) ≫
      (((resolution R b hb).isoLeftDerivedObj H 1).hom ≫
        (cyclesHomologyIso R b hb N).inv ≫ (cyclesAnnihilatorIso R b hb N).hom) =
    (((resolution R a ha).isoLeftDerivedObj H 1).hom ≫
      (cyclesHomologyIso R a ha N).inv ≫ (cyclesAnnihilatorIso R a ha N).hom) ≫ _
  calc
    _ = ((H.leftDerived 1).map (quotientInputMap R a b u₀ u₁ h) ≫
          ((resolution R b hb).isoLeftDerivedObj H 1).hom) ≫
        (cyclesHomologyIso R b hb N).inv ≫ (cyclesAnnihilatorIso R b hb N).hom := by
      simp only [Category.assoc]
    _ = (((resolution R a ha).isoLeftDerivedObj H 1).hom ≫
          HomologicalComplex.homologyMap (tensorInputComplexMap R a b ha hb u₀ u₁ h N) 1) ≫
        (cyclesHomologyIso R b hb N).inv ≫ (cyclesAnnihilatorIso R b hb N).hom := by rw [h₁]
    _ = ((resolution R a ha).isoLeftDerivedObj H 1).hom ≫
        (HomologicalComplex.homologyMap (tensorInputComplexMap R a b ha hb u₀ u₁ h N) 1 ≫
          (cyclesHomologyIso R b hb N).inv) ≫ (cyclesAnnihilatorIso R b hb N).hom := by
      simp only [Category.assoc]
    _ = ((resolution R a ha).isoLeftDerivedObj H 1).hom ≫
        ((cyclesHomologyIso R a ha N).inv ≫
          HomologicalComplex.cyclesMap (tensorInputComplexMap R a b ha hb u₀ u₁ h N) 1) ≫
          (cyclesAnnihilatorIso R b hb N).hom := by rw [h₂]
    _ = (((resolution R a ha).isoLeftDerivedObj H 1).hom ≫
          (cyclesHomologyIso R a ha N).inv) ≫
        (HomologicalComplex.cyclesMap (tensorInputComplexMap R a b ha hb u₀ u₁ h N) 1 ≫
          (cyclesAnnihilatorIso R b hb N).hom) := by simp only [Category.assoc]
    _ = (((resolution R a ha).isoLeftDerivedObj H 1).hom ≫
          (cyclesHomologyIso R a ha N).inv) ≫
        ((cyclesAnnihilatorIso R a ha N).hom ≫ annihilatorInputMap R a b u₀ u₁ h N) := by
      rw [h₃]
    _ = _ := by simp only [Category.assoc]

/-- The established coefficient-natural Tor comparison keeps the same actual input map. -/
@[reassoc]
lemma torOneNatIso_input_naturality (a b : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (u₀ u₁ : R) (h : u₀ * a = b * u₁)
    (N : ModuleCat.{u} Rᵐᵒᵖ) :
    ((((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).leftDerivedBifunctor 1).map
        (quotientInputMap R a b u₀ u₁ h)).app N) ≫ (torOneNatIso R b hb).hom.app N =
      (torOneNatIso R a ha).hom.app N ≫ annihilatorInputMap R a b u₀ u₁ h N :=
  torOneIso_input_naturality R a b ha hb u₀ u₁ h N

/-- Reduction reads first Tor by multiplication by the quotient ratio. -/
def annihilatorReductionMap (a b c : R) (h : a = b * c)
    (N : ModuleCat.{u} Rᵐᵒᵖ) : annihilator R a N ⟶ annihilator R b N :=
  annihilatorInputMap R a b 1 c (by simpa only [one_mul] using h) N

/-- Inclusion reads first Tor by the unchanged coefficient representative. -/
def annihilatorInclusionMap (a b c : R) (h : a = b * c)
    (N : ModuleCat.{u} Rᵐᵒᵖ) : annihilator R b N ⟶ annihilator R a N :=
  annihilatorInputMap R b a c 1 (by simpa only [mul_one, mul_comm c b] using h.symm) N

@[simp]
lemma annihilatorReductionMap_val (a b c : R) (h : a = b * c)
    (N : ModuleCat.{u} Rᵐᵒᵖ) (x : annihilator R a N) :
    ((annihilatorReductionMap R a b c h N).hom x).val = (op c : Rᵐᵒᵖ) • x.val := rfl

@[simp]
lemma annihilatorInclusionMap_val (a b c : R) (h : a = b * c)
    (N : ModuleCat.{u} Rᵐᵒᵖ) (x : annihilator R b N) :
    ((annihilatorInclusionMap R a b c h N).hom x).val = x.val := by
  change (op (1 : R) : Rᵐᵒᵖ) • x.val = x.val
  rw [op_one, one_smul]

@[reassoc]
lemma torOneIso_input_reduction_naturality (a b c : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (h : a = b * c) (N : ModuleCat.{u} Rᵐᵒᵖ) :
    ((((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).leftDerivedBifunctor 1).map
        (quotientReductionMap R a b c h)).app N) ≫ (torOneIso R b hb N).hom =
      (torOneIso R a ha N).hom ≫ annihilatorReductionMap R a b c h N :=
  torOneIso_input_naturality R a b ha hb 1 c _ N

@[reassoc]
lemma torOneIso_input_inclusion_naturality (a b c : R) (ha : IsLeftRegular a)
    (hb : IsLeftRegular b) (h : a = b * c) (N : ModuleCat.{u} Rᵐᵒᵖ) :
    ((((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).leftDerivedBifunctor 1).map
        (quotientInclusionMap R a b c h)).app N) ≫ (torOneIso R a ha N).hom =
      (torOneIso R b hb N).hom ≫ annihilatorInclusionMap R a b c h N :=
  torOneIso_input_naturality R b a hb ha c 1 _ N

end ModuleCat.DerivedTensor.Principal

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The actual principal input comparison computes the ordinary abutment map,
with the existing native tensor-convention comparison at both endpoints. -/
@[reassoc]
lemma principalAbutmentIso_input_naturality (f : Rᵐᵒᵖ →+* S)
    (N : ModuleCat.{u} S) (a b : R) (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (u₀ u₁ : R) (h : u₀ * a = b * u₁) :
    (((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).obj
        ((ModuleCat.restrictScalars f).obj N)).leftDerived 1).map
        (Principal.quotientInputMap R a b u₀ u₁ h) ≫
      (principalAbutmentIso f b hb N).hom =
    (principalAbutmentIso f a ha N).hom ≫
      Principal.annihilatorInputMap R a b u₀ u₁ h ((ModuleCat.restrictScalars f).obj N) := by
  let NR := (ModuleCat.restrictScalars f).obj N
  let e := NatIso.leftDerived (principalTensorConventionIso NR) 1
  have h₁ := e.hom.naturality (Principal.quotientInputMap R a b u₀ u₁ h)
  have h₂ := Principal.torOneNatIso_input_naturality R a b ha hb u₀ u₁ h NR
  change _ ≫ (e.hom.app _ ≫ (Principal.torOneNatIso R b hb).hom.app NR) =
    (e.hom.app _ ≫ (Principal.torOneNatIso R a ha).hom.app NR) ≫ _
  rw [← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]

/-- The principal quotient reduction multiplies the actual ordinary Tor readout by `c`. -/
@[reassoc]
lemma principalAbutmentIso_input_reduction_naturality (f : Rᵐᵒᵖ →+* S)
    (N : ModuleCat.{u} S) (a b c : R) (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (h : a = b * c) :
    (((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).obj
        ((ModuleCat.restrictScalars f).obj N)).leftDerived 1).map
        (Principal.quotientReductionMap R a b c h) ≫
      (principalAbutmentIso f b hb N).hom =
    (principalAbutmentIso f a ha N).hom ≫
      Principal.annihilatorReductionMap R a b c h ((ModuleCat.restrictScalars f).obj N) :=
  principalAbutmentIso_input_naturality f N a b ha hb 1 c _

/-- The principal quotient inclusion preserves the actual ordinary Tor coefficient readout. -/
@[reassoc]
lemma principalAbutmentIso_input_inclusion_naturality (f : Rᵐᵒᵖ →+* S)
    (N : ModuleCat.{u} S) (a b c : R) (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (h : a = b * c) :
    (((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).obj
        ((ModuleCat.restrictScalars f).obj N)).leftDerived 1).map
        (Principal.quotientInclusionMap R a b c h) ≫
      (principalAbutmentIso f a ha N).hom =
    (principalAbutmentIso f b hb N).hom ≫
      Principal.annihilatorInclusionMap R a b c h ((ModuleCat.restrictScalars f).obj N) :=
  principalAbutmentIso_input_naturality f N b a hb ha c 1 _

end ModuleCat.DerivedTensor.ChangeOfRingsTor
