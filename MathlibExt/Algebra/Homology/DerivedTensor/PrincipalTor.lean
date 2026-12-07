/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ModuleFactoryHomology
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementResolution
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.Linear

/-!
# Principal first Tor from the actual projective resolution

For a regular element a of a commutative ring R, the existing two-term projective resolution
of the right quotient R/aR computes its first tensor-derived functor. Over the opposite
commutative ring, the result is the actual submodule of coefficients annihilated by a.
The comparison is natural in all coefficient maps, with no coefficient-flatness assumption.

The proof identifies the resolution differential with scalar multiplication, tensors the
actual resolution, and uses its zero incoming degree-two differential. Its cycles are
identified with the actual scalar kernel by explicit inverse maps. The module factory's
H⁻¹ is then computed by the independently earned native projective-derived comparison.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite

universe u

namespace ModuleCat.DerivedTensor.Principal

variable (R : Type u) [CommRing R]

/-- The regular right module is isomorphic to the actual tensor unit over the opposite ring. -/
def regularTensorUnitIso : ModuleCat.RegularElement.rightRegular.{u, u} R ≅
    𝟙_ (ModuleCat.{u} Rᵐᵒᵖ) where
  hom := ModuleCat.ofHom
    { toFun := ULift.down
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  inv := ModuleCat.ofHom
    { toFun := ULift.up
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext x; rfl

/-- The actual central scalar endomorphism of a coefficient module. -/
def scalarMap (a : R) (N : ModuleCat.{u} Rᵐᵒᵖ) : N ⟶ N :=
  (op a : Rᵐᵒᵖ) • (𝟙 N)

/-- The actual coefficient submodule annihilated by a. -/
abbrev annihilator (a : R) (N : ModuleCat.{u} Rᵐᵒᵖ) : ModuleCat.{u} Rᵐᵒᵖ :=
  ModuleCat.of Rᵐᵒᵖ (LinearMap.ker (scalarMap R a N).hom)

/-- Inclusion of the actual scalar kernel in its coefficient module. -/
def annihilatorι (a : R) (N : ModuleCat.{u} Rᵐᵒᵖ) : annihilator R a N ⟶ N :=
  ModuleCat.ofHom (LinearMap.ker (scalarMap R a N).hom).subtype

instance annihilatorι_mono (a : R) (N : ModuleCat.{u} Rᵐᵒᵖ) :
    Mono (annihilatorι R a N) :=
  (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective

/-- Every actual coefficient map restricts to the scalar kernel. -/
def annihilatorMap (a : R) {N N' : ModuleCat.{u} Rᵐᵒᵖ} (g : N ⟶ N') :
    annihilator R a N ⟶ annihilator R a N' :=
  ModuleCat.ofHom
    { toFun x := ⟨g.hom x.val, by
        change (op a : Rᵐᵒᵖ) • g.hom x.val = 0
        rw [← g.hom.map_smul]
        exact (congrArg g.hom x.property).trans g.hom.map_zero⟩
      map_add' x y := by apply Subtype.ext; exact g.hom.map_add x.val y.val
      map_smul' r x := by apply Subtype.ext; exact g.hom.map_smul r x.val }

@[reassoc]
theorem annihilatorMap_ι (a : R) {N N' : ModuleCat.{u} Rᵐᵒᵖ} (g : N ⟶ N') :
    annihilatorMap R a g ≫ annihilatorι R a N' = annihilatorι R a N ≫ g := rfl

/-- The principal annihilators form a coefficient functor with the actual restricted maps. -/
def annihilatorFunctor (a : R) : ModuleCat.{u} Rᵐᵒᵖ ⥤ ModuleCat.{u} Rᵐᵒᵖ where
  obj N := annihilator R a N
  map g := annihilatorMap R a g
  map_id N := by ext x; rfl
  map_comp g h := by ext x; rfl

variable (a : R) (ha : IsLeftRegular a)

/-- The actual existing two-term projective resolution, without any new resolution backend. -/
abbrev resolution := ModuleCat.RegularElement.projectiveResolution.{u, u} R a ha

/-- Tensor the actual projective resolution with the coefficient module, degree by degree. -/
abbrev tensorComplex (N : ModuleCat.{u} Rᵐᵒᵖ) : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℕ :=
  (((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).flip.obj N).
    mapHomologicalComplex (ComplexShape.down ℕ)).obj (resolution R a ha).complex

/-- The actual tensor-unit identification of the degree-one tensor term. -/
def tensorTermIso (N : ModuleCat.{u} Rᵐᵒᵖ) : (tensorComplex R a ha N).X 1 ≅ N :=
  (((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).flip.obj N).
    mapIso (regularTensorUnitIso R)) ≪≫ (λ_ N)

/-- The regular-element presentation differential is the actual scalar map. -/
theorem resolution_d : (resolution R a ha).complex.d 1 0 =
    (op a : Rᵐᵒᵖ) • (𝟙 (ModuleCat.RegularElement.rightRegular.{u, u} R)) := by
  rw [ModuleCat.RegularElement.projectiveResolution_d_one_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  exact mul_comm _ _

/-- Tensoring the actual regular-element differential gives its scalar map on the tensor term. -/
theorem tensor_d (N : ModuleCat.{u} Rᵐᵒᵖ) :
    (tensorComplex R a ha N).d 1 0 =
      (op a : Rᵐᵒᵖ) • (𝟙 ((tensorComplex R a ha N).X 1)) := by
  let H := (curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).flip.obj N
  have hd := congrArg (fun f => H.map f) (resolution_d R a ha)
  simpa only [Functor.map_smul, Functor.map_id] using hd

/-- There are no incoming degree-two boundaries in the actual two-term tensor complex. -/
theorem tensor_d_two_one (N : ModuleCat.{u} Rᵐᵒᵖ) :
    (tensorComplex R a ha N).d 2 1 = 0 := by
  have hz : IsZero ((tensorComplex R a ha N).X 2) :=
    ((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).flip.obj N).map_isZero
      (ModuleCat.RegularElement.projectiveResolution_isZero_above R a ha 2 (by decide))
  exact hz.eq_of_src _ _

/-- The scalar annihilator determines the actual first homology: there are no degree-two
boundaries, so native homology projection identifies cycles with first homology. -/
def cyclesHomologyIso (N : ModuleCat.{u} Rᵐᵒᵖ) :
    (tensorComplex R a ha N).cycles 1 ≅ (tensorComplex R a ha N).homology 1 :=
  (tensorComplex R a ha N).isoHomologyπ 2 1 (ChainComplex.prev ℕ 1)
    (tensor_d_two_one R a ha N)

private theorem cycle_scalar_zero (N : ModuleCat.{u} Rᵐᵒᵖ)
    (z : (tensorComplex R a ha N).cycles 1) :
    (op a : Rᵐᵒᵖ) • ((tensorComplex R a ha N).iCycles 1).hom z = 0 := by
  have h := ConcreteCategory.congr_hom ((tensorComplex R a ha N).iCycles_d 1 0) z
  rw [tensor_d] at h
  exact h

/-- A cycle gives its actual coefficient in the scalar kernel. -/
def cyclesToAnnihilator (N : ModuleCat.{u} Rᵐᵒᵖ) :
    (tensorComplex R a ha N).cycles 1 ⟶ annihilator R a N :=
  ModuleCat.ofHom
    (((tensorComplex R a ha N).iCycles 1 ≫ (tensorTermIso R a ha N).hom).hom.
      codRestrict _ (fun z => by
        change (op a : Rᵐᵒᵖ) • (tensorTermIso R a ha N).hom.hom
          (((tensorComplex R a ha N).iCycles 1).hom z) = 0
        rw [← map_smul, cycle_scalar_zero, map_zero]))

@[reassoc]
theorem cyclesToAnnihilator_ι (N : ModuleCat.{u} Rᵐᵒᵖ) :
    cyclesToAnnihilator R a ha N ≫ annihilatorι R a N =
      (tensorComplex R a ha N).iCycles 1 ≫ (tensorTermIso R a ha N).hom := rfl

private theorem annihilatorRepresentative_closed (N : ModuleCat.{u} Rᵐᵒᵖ) :
    (annihilatorι R a N ≫ (tensorTermIso R a ha N).inv) ≫
      (tensorComplex R a ha N).d 1 0 = 0 := by
  rw [tensor_d]
  ext z
  change (op a : Rᵐᵒᵖ) • (tensorTermIso R a ha N).inv.hom z.val = 0
  rw [← map_smul]
  exact (congrArg (tensorTermIso R a ha N).inv.hom z.property).trans
    (tensorTermIso R a ha N).inv.hom.map_zero

/-- The coefficient kernel lifts to actual cycles through the tensor-unit identification. -/
def annihilatorToCycles (N : ModuleCat.{u} Rᵐᵒᵖ) :
    annihilator R a N ⟶ (tensorComplex R a ha N).cycles 1 :=
  (tensorComplex R a ha N).liftCycles
    (annihilatorι R a N ≫ (tensorTermIso R a ha N).inv) 0
    (ChainComplex.next_nat_succ 0) (annihilatorRepresentative_closed R a ha N)

@[reassoc]
theorem annihilatorToCycles_iCycles (N : ModuleCat.{u} Rᵐᵒᵖ) :
    annihilatorToCycles R a ha N ≫ (tensorComplex R a ha N).iCycles 1 =
      annihilatorι R a N ≫ (tensorTermIso R a ha N).inv :=
  (tensorComplex R a ha N).liftCycles_i _ 0 (ChainComplex.next_nat_succ 0) _

/-- Cycles identify with the actual scalar annihilator by explicit inverse maps. -/
def cyclesAnnihilatorIso (N : ModuleCat.{u} Rᵐᵒᵖ) :
    (tensorComplex R a ha N).cycles 1 ≅ annihilator R a N where
  hom := cyclesToAnnihilator R a ha N
  inv := annihilatorToCycles R a ha N
  hom_inv_id := by
    apply (cancel_mono ((tensorComplex R a ha N).iCycles 1)).1
    rw [Category.assoc, annihilatorToCycles_iCycles, ← Category.assoc,
      cyclesToAnnihilator_ι, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (annihilatorι R a N)).1
    rw [Category.assoc, cyclesToAnnihilator_ι, ← Category.assoc,
      annihilatorToCycles_iCycles, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.id_comp]

/-- First Tor of the principal quotient is the actual scalar annihilator. The isomorphism
is earned from the existing projective resolution and its explicit tensor homology. -/
def torOneIso (N : ModuleCat.{u} Rᵐᵒᵖ) :
    (((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).leftDerivedBifunctor 1).obj
      (ModuleCat.RegularElement.quotient.{u, u} R a)).obj N ≅ annihilator R a N :=
  (resolution R a ha).isoLeftDerivedObj
    ((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).flip.obj N) 1 ≪≫
    (cyclesHomologyIso R a ha N).symm ≪≫ cyclesAnnihilatorIso R a ha N

private theorem tensorTermIso_naturality {N N' : ModuleCat.{u} Rᵐᵒᵖ} (g : N ⟶ N') :
    ((coefficientComplexFamily (ComplexShape.down ℕ) (resolution R a ha).complex).map g).f 1 ≫
        (tensorTermIso R a ha N').hom =
      (tensorTermIso R a ha N).hom ≫ g := by
  change _ ≫ (((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).flip.obj N').map
      (regularTensorUnitIso R).hom ≫ (λ_ N').hom) = _
  rw [← Category.assoc, ← ((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).flip.map g).
    naturality (regularTensorUnitIso R).hom, Category.assoc]
  change _ ≫ ((𝟙_ (ModuleCat.{u} Rᵐᵒᵖ) ◁ g) ≫ (λ_ N').hom) = _
  rw [leftUnitor_naturality]

private theorem cyclesAnnihilatorIso_naturality
    {N N' : ModuleCat.{u} Rᵐᵒᵖ} (g : N ⟶ N') :
    HomologicalComplex.cyclesMap
        ((coefficientComplexFamily (ComplexShape.down ℕ) (resolution R a ha).complex).map g) 1 ≫
      (cyclesAnnihilatorIso R a ha N').hom =
    (cyclesAnnihilatorIso R a ha N).hom ≫ annihilatorMap R a g := by
  apply (cancel_mono (annihilatorι R a N')).1
  change (_ ≫ cyclesToAnnihilator R a ha N') ≫ _ =
    (cyclesToAnnihilator R a ha N ≫ annihilatorMap R a g) ≫ _
  rw [Category.assoc, cyclesToAnnihilator_ι, Category.assoc,
    annihilatorMap_ι, ← Category.assoc, cyclesToAnnihilator_ι,
    ← Category.assoc, HomologicalComplex.cyclesMap_i, Category.assoc,
    tensorTermIso_naturality, ← Category.assoc]

private theorem cyclesHomologyIso_inv_naturality
    {N N' : ModuleCat.{u} Rᵐᵒᵖ} (g : N ⟶ N') :
    HomologicalComplex.homologyMap
        ((coefficientComplexFamily (ComplexShape.down ℕ) (resolution R a ha).complex).map g) 1 ≫
      (cyclesHomologyIso R a ha N').inv =
    (cyclesHomologyIso R a ha N).inv ≫ HomologicalComplex.cyclesMap
      ((coefficientComplexFamily (ComplexShape.down ℕ) (resolution R a ha).complex).map g) 1 := by
  apply (cancel_mono (cyclesHomologyIso R a ha N').hom).1
  change (_ ≫ _) ≫ (tensorComplex R a ha N').homologyπ 1 =
    (_ ≫ _) ≫ (tensorComplex R a ha N').homologyπ 1
  rw [Category.assoc, (cyclesHomologyIso R a ha N').inv_hom_id,
    Category.comp_id, Category.assoc, ← HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, (cyclesHomologyIso R a ha N).inv_hom_id, Category.id_comp]

/-- The principal first-Tor comparison is natural in every coefficient map. -/
def torOneNatIso :
    ((curriedTensor (ModuleCat.{u} Rᵐᵒᵖ)).leftDerivedBifunctor 1).obj
        (ModuleCat.RegularElement.quotient.{u, u} R a) ≅ annihilatorFunctor R a :=
  NatIso.ofComponents (torOneIso R a ha)
    (fun {N N'} g => by
      have h := (projectiveTorNatIso Rᵐᵒᵖ (resolution R a ha) 1).hom.naturality g
      change _ ≫ ((_ ≫ (cyclesHomologyIso R a ha N').inv) ≫
          (cyclesAnnihilatorIso R a ha N').hom) = _
      rw [← Category.assoc, ← Category.assoc, h, Category.assoc,
        cyclesHomologyIso_inv_naturality, ← Category.assoc,
        Category.assoc, cyclesAnnihilatorIso_naturality, ← Category.assoc]
      rfl)

variable [HasDerivedCategory (ModuleCat.{u} Rᵐᵒᵖ)]

/-- The independently constructed module factory has the actual principal annihilator as
H⁻¹, naturally in all coefficient maps and without a global K-flat replacement input. -/
def factoryTorOneNatIso :
    moduleFactoryHomology Rᵐᵒᵖ (ModuleCat.RegularElement.quotient.{u, u} R a) 1 ≅
      annihilatorFunctor R a :=
  moduleFactoryTorNatIso Rᵐᵒᵖ (resolution R a ha) 1 ≪≫ torOneNatIso R a ha

end ModuleCat.DerivedTensor.Principal
