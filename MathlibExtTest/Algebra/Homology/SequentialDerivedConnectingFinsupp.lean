/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialHolimRightDerived
public import MathlibExt.Algebra.Homology.SequentialResolutionConnecting
public import MathlibExt.CategoryTheory.Abelian.RightDerived.FinsuppShiftConnecting

/-!
# A nonsplit finite-support client of the actual derived connecting maps

The coefficient world is the category of modules over 𝔽₂. The original extension
tower has terms `W = 𝔽₂ × (ℕ →₀ 𝔽₂)` and transition
`S(a,v) = (a,a e₀ + shift v)`. Its kernel is the original prepend-zero shift
tower and its quotient is the constant scalar tower. Each degree is split.

The original native connecting map sends the compatible scalar one to the
nonzero constant-e₀ class. The actual derived-limit comparison reads that class
in degree-one homology of the native shifted-cone holim and of every supplied
injective-resolution limit. Its image under the kernel inclusion into W is zero.
The nonzero class prevents a compatible inverse-limit lift and hence a tower
section. An actual diagonal coefficient map to 𝔽₂ × 𝔽₂ retains nonvanishing.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.InverseTower HomologicalComplex Opposite

namespace SequentialDerivedConnectingFinsupp

abbrev k := FinsuppShiftConnecting.F₂

local instance : EnoughInjectives (ℕᵒᵖ ⥤ ModuleCat.{0} k) :=
  CategoryTheory.InverseTower.enoughInjectives_inverseTower

/-- The exact original kernel, extension, quotient, and maps are reused. -/
abbrev system := FinsuppShiftConnecting.system

abbrev kernelTower := FinsuppShiftConnecting.kernelTower
abbrev extensionTower := FinsuppShiftConnecting.extensionTower
abbrev scalarTower := FinsuppShiftConnecting.scalarTower

/-- Every stage is split, with the original projection and scalar section. -/
theorem degreewise_split (n : ℕ) :
    Nonempty ((system.map ((evaluation ℕᵒᵖ (ModuleCat.{0} k)).obj (op n))).Splitting) :=
  ⟨FinsuppShiftConnecting.degreewiseSplitting n⟩

/-- Scalar one in the actual inverse limit of the original constant quotient. -/
abbrev scalarUnit := FinsuppShiftConnecting.scalarUnit

/-- Its value under the original native first-derived connecting morphism. -/
def derivedClass : SequentialCoefficient.derivedOne.obj kernelTower :=
  (SequentialConnecting.connecting system FinsuppShiftConnecting.system_shortExact).hom scalarUnit

/-- The concrete value is the original constant-e₀ class, not a chosen output. -/
theorem derivedClass_eq_basis : derivedClass = FinsuppShift.rightDerivedBasis (R := k) (1 : k) :=
  FinsuppShiftConnecting.connecting_scalarUnit

/-- Finite support of a proposed difference preimage proves this class nonzero. -/
theorem derivedClass_ne_zero : derivedClass ≠ 0 :=
  FinsuppShiftConnecting.connecting_scalarUnit_ne_zero

/-- The actual derived map of the kernel inclusion kills the same class in W. -/
theorem derivedClass_extension_zero :
    (SequentialCoefficient.derivedOne.map FinsuppShiftConnecting.inclusion).hom derivedClass = 0 :=
  FinsuppShiftConnecting.connecting_scalarUnit_extension_zero

/-- The original product quotient still reads the constant-e₀ class. -/
theorem derivedClass_cokernel_read :
    (sequentialLimOneIsoRightDerived kernelTower).hom.hom derivedClass =
      FinsuppShift.limOneBasis (R := k) (1 : k) := by
  change FinsuppShiftConnecting.limOneConnecting.hom scalarUnit = _
  exact FinsuppShiftConnecting.limOneConnecting_scalarUnit

/-- The difference-cokernel image in the extension is zero as well. -/
theorem derivedClass_cokernel_extension_zero :
    (sequentialLimOneMap FinsuppShiftConnecting.inclusion).hom
      ((sequentialLimOneIsoRightDerived kernelTower).hom.hom derivedClass) = 0 := by
  rw [derivedClass_cokernel_read]
  exact AugmentedFinsuppShift.limOneBasis_extension_zero (1 : k)

/-- The actual degree-one cohomology class of the native degree-zero tower holim. -/
def holimClass : (CochainComplex.SequentialHolimRightDerived.holim kernelTower).homology 1 :=
  (CochainComplex.SequentialHolimRightDerived.connecting system
    FinsuppShiftConnecting.system_shortExact).hom scalarUnit

/-- Its literal derived reading is the original nonzero connecting value. -/
theorem holimClass_read :
    (CochainComplex.SequentialHolimRightDerived.homologyOneIso kernelTower).hom.hom holimClass =
      derivedClass := by
  change (CochainComplex.SequentialHolimRightDerived.connecting system
    FinsuppShiftConnecting.system_shortExact ≫
      (CochainComplex.SequentialHolimRightDerived.homologyOneIso kernelTower).hom).hom
        scalarUnit = derivedClass
  rw [CochainComplex.SequentialHolimRightDerived.connecting_read]; rfl

/-- The native shifted-cone holim has a genuinely nonzero degree-one class. -/
theorem holimClass_ne_zero : holimClass ≠ 0 := by
  intro h
  apply derivedClass_ne_zero
  rw [← holimClass_read, h, map_zero]

/-- The same holim class reads as the original constant-e₀ difference-cokernel class. -/
theorem holimClass_cokernel_read :
    (CochainComplex.degreeZeroTowerHolimHomologyOneIso kernelTower).hom.hom holimClass =
      FinsuppShift.limOneBasis (R := k) (1 : k) := by
  rw [← CochainComplex.SequentialHolimRightDerived.homologyOneIso_concrete]
  rw [ModuleCat.comp_apply, holimClass_read, derivedClass_cokernel_read]

/-- The W image is zero after the actual derived reading of the native holim class. -/
theorem holimClass_extension_read_zero :
    (SequentialCoefficient.derivedOne.map FinsuppShiftConnecting.inclusion).hom
      ((CochainComplex.SequentialHolimRightDerived.homologyOneIso kernelTower).hom.hom
        holimClass) = 0 := by
  rw [holimClass_read]
  exact derivedClass_extension_zero

/-- No actual compatible extension-limit element projects to scalar one. -/
theorem no_compatible_scalarUnit_lift :
    ¬ ∃ w : limit extensionTower,
      (limMap FinsuppShiftConnecting.scalarProjection).hom w = scalarUnit := by
  rintro ⟨w, hw⟩
  apply derivedClass_ne_zero
  change (SequentialConnecting.connecting system FinsuppShiftConnecting.system_shortExact).hom
    scalarUnit = 0
  rw [← hw]
  change (limMap system.g ≫
    SequentialConnecting.connecting system FinsuppShiftConnecting.system_shortExact).hom w = 0
  rw [SequentialConnecting.limitMap_connecting_zero]; rfl

/-- Nonvanishing of the element implies nonvanishing of the entire native map. -/
theorem connecting_ne_zero :
    SequentialConnecting.connecting system FinsuppShiftConnecting.system_shortExact ≠ 0 := by
  intro h
  apply derivedClass_ne_zero
  change (SequentialConnecting.connecting system FinsuppShiftConnecting.system_shortExact).hom
    scalarUnit = 0
  rw [h]; rfl

/-- Degreewise split quotient maps have a genuinely nonepimorphic inverse-limit map. -/
theorem limit_scalarProjection_not_epi :
    ¬ Epi (limMap FinsuppShiftConnecting.scalarProjection) := by
  intro h
  letI := h
  exact connecting_ne_zero
    (SequentialResolutionConnecting.connecting_zero_of_epi_limitMap system
      FinsuppShiftConnecting.system_shortExact)

/-- No section exists in the actual category of inverse towers. -/
theorem no_tower_section :
    ¬ ∃ s : scalarTower ⟶ extensionTower,
      s ≫ FinsuppShiftConnecting.scalarProjection = 𝟙 scalarTower :=
  SequentialResolutionConnecting.no_tower_section_of_connecting_ne_zero system
    FinsuppShiftConnecting.system_shortExact connecting_ne_zero

/-- The original degreewise split system is nonsplit as a short complex of towers. -/
theorem system_not_split : ¬ Nonempty system.Splitting := by
  rintro ⟨s⟩
  exact no_tower_section ⟨s.s, s.s_g⟩

section Resolution

variable (I : InjectiveResolution kernelTower)

/-- The same connecting class in the actual limit of the supplied resolution tower. -/
def resolutionClass : SequentialResolutionConnecting.homology I :=
  (SequentialResolutionConnecting.connecting system
    FinsuppShiftConnecting.system_shortExact I).hom scalarUnit

/-- Reading the actual Milnor realization recovers the original derived class. -/
theorem resolutionClass_read :
    (SequentialResolutionConnecting.realization I).inv.hom (resolutionClass I) =
      derivedClass := by
  change (SequentialResolutionConnecting.connecting system
    FinsuppShiftConnecting.system_shortExact I ≫
      (SequentialResolutionConnecting.realization I).inv).hom scalarUnit = derivedClass
  rw [SequentialResolutionConnecting.connecting_read]; rfl

/-- Every actual injective-resolution limit carries this nonzero H¹ class. -/
theorem resolutionClass_ne_zero : resolutionClass I ≠ 0 := by
  intro h
  apply derivedClass_ne_zero
  rw [← resolutionClass_read I, h, map_zero]

/-- The original Milnor realization sends the exact nonzero derived class to
this actual resolution-limit homology class. -/
theorem realization_derivedClass :
    (SequentialResolutionConnecting.realization I).hom.hom derivedClass = resolutionClass I := by
  rw [← resolutionClass_read I, ModuleCat.hom_inv_apply]

/-- Neither coordinate presentation assumes a vanishing first derived limit. -/
theorem resolution_connecting_ne_zero :
    SequentialResolutionConnecting.connecting system
      FinsuppShiftConnecting.system_shortExact I ≠ 0 := by
  intro h
  apply resolutionClass_ne_zero I
  change (SequentialResolutionConnecting.connecting system
    FinsuppShiftConnecting.system_shortExact I).hom scalarUnit = 0
  rw [h]; rfl

end Resolution

section DiagonalCoefficients

/-- An actual coefficient map between different module objects over the same field. -/
def diagonal : k →ₗ[k] k × k :=
  (LinearMap.id : k →ₗ[k] k).prod (LinearMap.id : k →ₗ[k] k)

abbrev pairKernelTower : ℕᵒᵖ ⥤ ModuleCat.{0} k :=
  FinsuppShift.shiftTower (R := k) (M := k × k)

/-- The original coefficient map on finitely supported vectors and shift towers. -/
abbrev diagonalTowerMap : kernelTower ⟶ pairKernelTower :=
  FinsuppShift.coefficientTowerMap diagonal

/-- The actual derived functor acts on the actual coefficient tower morphism. -/
def diagonalClass : SequentialCoefficient.derivedOne.obj pairKernelTower :=
  (SequentialCoefficient.derivedOne.map diagonalTowerMap).hom derivedClass

/-- Native derived naturality computes the diagonal coefficient class. -/
theorem diagonalClass_eq_basis :
    diagonalClass = FinsuppShift.rightDerivedBasis (R := k) ((1 : k), (1 : k)) := by
  rw [diagonalClass, derivedClass_eq_basis]
  have h := congrArg (fun f : k →ₗ[k] SequentialCoefficient.derivedOne.obj pairKernelTower =>
    f (1 : k)) (FinsuppShift.rightDerivedBasis_coefficientMap diagonal)
  exact h

/-- The diagonal coefficient map preserves a genuinely nonzero obstruction. -/
theorem diagonalClass_ne_zero : diagonalClass ≠ 0 := by
  rw [diagonalClass_eq_basis]
  apply FinsuppShift.rightDerivedBasis_ne_zero
  intro h
  have h₁ := congrArg Prod.fst h
  exact (one_ne_zero : (1 : k) ≠ 0) h₁

/-- The actual target holim class is obtained from its earned H¹ comparison. -/
def diagonalHolimClass :
    (CochainComplex.SequentialHolimRightDerived.holim pairKernelTower).homology 1 :=
  (CochainComplex.SequentialHolimRightDerived.homologyOneIso pairKernelTower).inv.hom diagonalClass

/-- Its literal native homology comparison returns the actual coefficient-derived map. -/
theorem diagonalHolimClass_read :
    (CochainComplex.SequentialHolimRightDerived.homologyOneIso pairKernelTower).hom.hom
      diagonalHolimClass = (SequentialCoefficient.derivedOne.map diagonalTowerMap).hom derivedClass := by
  change (CochainComplex.SequentialHolimRightDerived.homologyOneIso pairKernelTower).hom.hom
    ((CochainComplex.SequentialHolimRightDerived.homologyOneIso pairKernelTower).inv.hom
      diagonalClass) = diagonalClass
  exact ModuleCat.hom_inv_apply _ _

/-- Nonzero coefficient-derived naturality yields nonzero native target cohomology. -/
theorem diagonalHolimClass_ne_zero : diagonalHolimClass ≠ 0 := by
  intro h
  apply diagonalClass_ne_zero
  change (SequentialCoefficient.derivedOne.map diagonalTowerMap).hom derivedClass = 0
  rw [← diagonalHolimClass_read, h, map_zero]

/-- The chosen resolution-homology functor uses the actual native descent of
the diagonal tower map at this coefficient client. -/
def diagonalChosenResolutionClass :
    SequentialResolutionConnecting.homology (injectiveResolution pairKernelTower) :=
  ((SequentialResolutionConnecting.chosenHomologyFunctor (C := ModuleCat.{0} k)).map
    diagonalTowerMap).hom (resolutionClass (injectiveResolution kernelTower))

/-- Reading the native descent on actual limit-complex homology gives the
same derived diagonal coefficient class. -/
theorem diagonalChosenResolutionClass_read :
    (SequentialResolutionConnecting.realization (injectiveResolution pairKernelTower)).inv.hom
      diagonalChosenResolutionClass = diagonalClass := by
  change (homologyMap (limMap (resolutionTowerMap
    (InjectiveResolution.desc diagonalTowerMap (injectiveResolution pairKernelTower)
      (injectiveResolution kernelTower)))) 1 ≫
        (SequentialResolutionConnecting.realization (injectiveResolution pairKernelTower)).inv).hom
          (resolutionClass (injectiveResolution kernelTower)) = diagonalClass
  rw [SequentialDerivedMilnor.resolutionRealizationIso_inv_naturality diagonalTowerMap
    (injectiveResolution kernelTower) (injectiveResolution pairKernelTower)
    (InjectiveResolution.desc diagonalTowerMap (injectiveResolution pairKernelTower)
      (injectiveResolution kernelTower))
    (InjectiveResolution.desc_commutes_zero diagonalTowerMap
      (injectiveResolution pairKernelTower) (injectiveResolution kernelTower))]
  rw [ModuleCat.comp_apply, resolutionClass_read]; rfl

/-- The native chosen descent therefore preserves a nonzero H¹ class in the
actual inverse-resolution limit, rather than merely between selected models. -/
theorem diagonalChosenResolutionClass_ne_zero : diagonalChosenResolutionClass ≠ 0 := by
  intro h
  apply diagonalClass_ne_zero
  rw [← diagonalChosenResolutionClass_read, h, map_zero]

/-- The target Milnor realization identifies the actual native descent value. -/
theorem realization_diagonalClass :
    (SequentialResolutionConnecting.realization (injectiveResolution pairKernelTower)).hom.hom
      diagonalClass = diagonalChosenResolutionClass := by
  rw [← diagonalChosenResolutionClass_read, ModuleCat.hom_inv_apply]

end DiagonalCoefficients

end SequentialDerivedConnectingFinsupp
