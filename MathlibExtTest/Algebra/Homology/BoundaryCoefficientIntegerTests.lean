/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.BoundaryImageLoopTests
public import MathlibExt.Algebra.Homology.CartanEilenberg.BoundaryCycles
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Integer chain/cochain and exact coefficient clients

Both integer complexes have multiplication by two in every allowed differential.
Restriction from ZMod 4 modules to integer modules is natively exact. Doubling
is exact by its constructed self-adjunction. The direct coefficient map and
the restriction/doubling interchange chart are defined before image transport.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace BoundaryCoefficientIntegerClients

open BoundaryImageLoopClients

def integerChain : ChainComplex (ModuleCat R) ℤ :=
  ChainComplex.of (fun _ => M) (fun _ => scalar (2 : R)) (fun _ => two_square)

def integerCochain : CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.of (fun _ => M) (fun _ => scalar (2 : R)) (fun _ => two_square)

def chainEnd (a : R) : integerChain ⟶ integerChain :=
  ChainComplex.ofHom (fun _ => scalar a) (by
    intro q
    simp only [integerChain, ChainComplex.of_d]
    rw [scalar_comp, scalar_comp, mul_comm])

def cochainEnd (a : R) : integerCochain ⟶ integerCochain :=
  CochainComplex.ofHom (fun _ => scalar a) (by
    intro q
    simp only [integerCochain, CochainComplex.of_d]
    rw [scalar_comp, scalar_comp, mul_comm])

theorem integerChain_dFrom (q : ℤ) : integerChain.dFrom q = scalar (2 : R) := by
  have hrel : (ComplexShape.down ℤ).Rel q (q - 1) := by
    change q - 1 + 1 = q
    omega
  have hn := (ComplexShape.down ℤ).next_eq' hrel
  change integerChain.d q ((ComplexShape.down ℤ).next q) = scalar (2 : R)
  rw [hn]
  change ChainComplex.of.d (fun _ : ℤ => M) (fun _ => scalar (2 : R)) q (q - 1) = _
  have hq : q = q - 1 + 1 := by omega
  simp [ChainComplex.of.d, hq]

theorem integerCochain_dFrom (q : ℤ) : integerCochain.dFrom q = scalar (2 : R) := by
  have hrel : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
  have hn := (ComplexShape.up ℤ).next_eq' hrel
  change integerCochain.d q ((ComplexShape.up ℤ).next q) = scalar (2 : R)
  rw [hn]
  simp only [integerCochain, CochainComplex.of_d]

/-- The two distinct shape orientations both retain the original nonzero differential. -/
example : integerChain.dFrom (-17) (1 : R) = (2 : R) := by
  rw [integerChain_dFrom, scalar_apply, mul_one]

example : integerCochain.dFrom 11 (3 : R) = (2 : R) := by
  rw [integerCochain_dFrom, scalar_apply]
  decide

theorem chainEnd_three_ne_id : chainEnd (3 : R) ≠ 𝟙 integerChain := by
  intro h
  have hx := congrArg (fun f : integerChain ⟶ integerChain => f.f (-17) (1 : R)) h
  change (3 : R) * 1 = 1 at hx
  norm_num at hx

theorem cochainEnd_three_ne_id : cochainEnd (3 : R) ≠ 𝟙 integerCochain := by
  intro h
  have hx := congrArg (fun f : integerCochain ⟶ integerCochain => f.f 11 (1 : R)) h
  change (3 : R) * 1 = 1 at hx
  norm_num at hx

def chainBoundaryWitness (q : ℤ) : integerChain.boundaryFrom q :=
  factorThruImage (integerChain.dFrom q) (1 : R)

def cochainBoundaryWitness (q : ℤ) : integerCochain.boundaryFrom q :=
  factorThruImage (integerCochain.dFrom q) (1 : R)

theorem chainBoundaryWitness_coordinate (q : ℤ) :
    image.ι (integerChain.dFrom q) (chainBoundaryWitness q) = (2 : R) := by
  have h := congrArg (fun f : M ⟶ M => f (1 : R)) (image.fac (integerChain.dFrom q))
  change image.ι (integerChain.dFrom q) (chainBoundaryWitness q) =
    integerChain.dFrom q (1 : R) at h
  simpa only [integerChain_dFrom, scalar_apply, mul_one] using h

theorem cochainBoundaryWitness_coordinate (q : ℤ) :
    image.ι (integerCochain.dFrom q) (cochainBoundaryWitness q) = (2 : R) := by
  have h := congrArg (fun f : M ⟶ M => f (1 : R)) (image.fac (integerCochain.dFrom q))
  change image.ι (integerCochain.dFrom q) (cochainBoundaryWitness q) =
    integerCochain.dFrom q (1 : R) at h
  simpa only [integerCochain_dFrom, scalar_apply, mul_one] using h

abbrev restriction := ModuleCat.restrictScalars (Int.castRingHom R)
abbrev doubleZ := ModuleCat.doubleFunctor ℤ
abbrev coefficient := restriction ⋙ doubleZ
abbrev reversedCoefficient := ModuleCat.doubleFunctor R ⋙ restriction

/-- Epi preservation is earned from the native exactness of actual restriction of scalars. -/
local instance restriction_preservesEpimorphisms : restriction.PreservesEpimorphisms :=
  Functor.preservesEpimorphisms_of_map_exact restriction
    (ModuleCat.restrictScalars_map_exact (Int.castRingHom R))

/-- This is a direct integer-linear coefficient map, preformed on the actual pair module. -/
def directDoubledScalar (a : R) : coefficient.obj M ⟶ coefficient.obj M :=
  ModuleCat.ofHom
    { toFun x := (a * x.1, a * x.2)
      map_add' x y := by
        apply Prod.ext
        · change a * (x.1 + y.1) = a * x.1 + a * y.1
          ring
        · change a * (x.2 + y.2) = a * x.2 + a * y.2
          ring
      map_smul' n x := by
        change (a * ((n : R) * x.1), a * ((n : R) * x.2)) =
          ((n : R) * (a * x.1), (n : R) * (a * x.2))
        apply Prod.ext <;> ring }

@[simp] theorem directDoubledScalar_apply (a : R) (x : R × R) :
    directDoubledScalar a x = (a * x.1, a * x.2) := rfl

theorem coefficient_map_scalar (a : R) : coefficient.map (scalar a) = directDoubledScalar a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- Restriction and doubling are compared by their actual identity map on pair coordinates. -/
def restrictionDoubleIso : coefficient ≅ reversedCoefficient :=
  NatIso.ofComponents (fun N => LinearEquiv.toModuleIso
    { toFun := fun x => x
      invFun := fun x => x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }) (by
        intro N N' f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl)

@[simp] theorem restrictionDoubleIso_coordinate (x : R × R) :
    (restrictionDoubleIso.app M).hom x = x := rfl

/-- The independently composed two coefficient maps use the actual scalar product. -/
theorem directDoubledScalar_comp (a b : R) :
    directDoubledScalar a ≫ directDoubledScalar b = directDoubledScalar (b * a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change b * (a * x.1) = (b * a) * x.1
    ring
  · change b * (a * x.2) = (b * a) * x.2
    ring

example : directDoubledScalar (3 : R) ((1 : R), (3 : R)) = ((3 : R), (1 : R)) := by
  change ((3 : R) * 1, (3 : R) * 3) = (3, 1)
  decide

example : directDoubledScalar ((3 : R) * 3) ((1 : R), (3 : R)) = ((1 : R), (3 : R)) := by
  change (((3 : R) * 3) * 1, ((3 : R) * 3) * 3) = (1, 3)
  decide

abbrev CoefficientChain := (coefficient.mapHomologicalComplex (ComplexShape.down ℤ)).obj integerChain
abbrev RestrictedCochain := (restriction.mapHomologicalComplex (ComplexShape.up ℤ)).obj integerCochain

theorem CoefficientChain_dFrom (q : ℤ) :
    CoefficientChain.dFrom q = directDoubledScalar (2 : R) := by
  change coefficient.map (integerChain.dFrom q) = directDoubledScalar (2 : R)
  rw [integerChain_dFrom, coefficient_map_scalar]

example : CoefficientChain.dFrom (-17) ((1 : R), (3 : R)) = ((2 : R), (2 : R)) := by
  rw [CoefficientChain_dFrom, directDoubledScalar_apply]
  decide

/-- Image transport retains a nonzero original witness in both actual coefficient coordinates. -/
theorem coefficient_chain_boundary_coordinate (q : ℤ) :
    image.ι (CoefficientChain.dFrom q)
        ((boundaryCoefficientIso coefficient integerChain q).hom
          (chainBoundaryWitness q, chainBoundaryWitness q)) = ((2 : R), (2 : R)) := by
  have h := congrArg
    (fun f : coefficient.obj (integerChain.boundaryFrom q) ⟶ CoefficientChain.xNext q =>
      f (chainBoundaryWitness q, chainBoundaryWitness q))
    (boundaryCoefficientIso_hom_ι coefficient integerChain q)
  change image.ι (CoefficientChain.dFrom q)
      ((boundaryCoefficientIso coefficient integerChain q).hom
        (chainBoundaryWitness q, chainBoundaryWitness q)) =
    (image.ι (integerChain.dFrom q) (chainBoundaryWitness q),
      image.ι (integerChain.dFrom q) (chainBoundaryWitness q)) at h
  simpa only [chainBoundaryWitness_coordinate] using h

theorem restricted_cochain_boundary_coordinate (q : ℤ) :
    image.ι (RestrictedCochain.dFrom q)
        ((boundaryCoefficientIso restriction integerCochain q).hom (cochainBoundaryWitness q)) =
      (2 : R) := by
  have h := congrArg
    (fun f : restriction.obj (integerCochain.boundaryFrom q) ⟶ RestrictedCochain.xNext q =>
      f (cochainBoundaryWitness q)) (boundaryCoefficientIso_hom_ι restriction integerCochain q)
  change image.ι (RestrictedCochain.dFrom q)
      ((boundaryCoefficientIso restriction integerCochain q).hom (cochainBoundaryWitness q)) =
    image.ι (integerCochain.dFrom q) (cochainBoundaryWitness q) at h
  exact h.trans (cochainBoundaryWitness_coordinate q)

/-- Actual term maps retain their coefficient coordinates in the outgoing short-complex map. -/
example :
    (outgoingCycleBoundaryMap
      ((coefficient.mapHomologicalComplex (ComplexShape.down ℤ)).map (chainEnd (3 : R)))
      (-17)).τ₂ ((1 : R), (3 : R)) = ((3 : R), (1 : R)) := by
  change ((3 : R) * 1, (3 : R) * 3) = (3, 1)
  decide

/-- Successive coefficient comparisons have the independently computed nonzero pair coordinates. -/
theorem successive_boundary_coordinate (q : ℤ) :
    image.ι (CoefficientChain.dFrom q)
      ((doubleZ.map (boundaryCoefficientIso restriction integerChain q).hom ≫
          (boundaryCoefficientIso doubleZ
            ((restriction.mapHomologicalComplex (ComplexShape.down ℤ)).obj integerChain) q).hom ≫
          (boundaryFromIso (coefficientComplexCompIso restriction doubleZ integerChain) q).hom)
        (chainBoundaryWitness q, chainBoundaryWitness q)) = ((2 : R), (2 : R)) := by
  rw [boundaryCoefficientIso_comp]
  exact coefficient_chain_boundary_coordinate q

/-- The independently constructed coefficient interchange retains the same actual image witness. -/
theorem interchanged_boundary_coordinate (q : ℤ) :
    image.ι
      (((reversedCoefficient.mapHomologicalComplex (ComplexShape.down ℤ)).obj integerChain).dFrom q)
      (boundaryFromMap
        ((NatTrans.mapHomologicalComplex restrictionDoubleIso.hom
          (ComplexShape.down ℤ)).app integerChain) q
        ((boundaryCoefficientIso coefficient integerChain q).hom
          (chainBoundaryWitness q, chainBoundaryWitness q))) = ((2 : R), (2 : R)) := by
  let α := (NatTrans.mapHomologicalComplex restrictionDoubleIso.hom
    (ComplexShape.down ℤ)).app integerChain
  let z := (boundaryCoefficientIso coefficient integerChain q).hom
    (chainBoundaryWitness q, chainBoundaryWitness q)
  have h := congrArg
    (fun f : CoefficientChain.boundaryFrom q ⟶
      ((reversedCoefficient.mapHomologicalComplex (ComplexShape.down ℤ)).obj integerChain).xNext q =>
      f z) (boundaryFromMap_ι α q)
  change image.ι
      (((reversedCoefficient.mapHomologicalComplex (ComplexShape.down ℤ)).obj integerChain).dFrom q)
      (boundaryFromMap α q z) = image.ι (CoefficientChain.dFrom q) z at h
  exact h.trans (coefficient_chain_boundary_coordinate q)

/-- The actual original cycles retain their rescaled coordinates under restriction. -/
example (q : ℤ) (z : integerCochain.cycles q) :
    RestrictedCochain.iCycles q ((cycleCoefficientIso restriction integerCochain q).hom z) =
      integerCochain.iCycles q z := by
  have h := congrArg
    (fun f : restriction.obj (integerCochain.cycles q) ⟶ RestrictedCochain.X q => f z)
    (cycleCoefficientIso_hom_iCycles restriction integerCochain q)
  exact h

section OldNatCaller

def natChain : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (fun _ => M) (fun _ => scalar (2 : R)) (fun _ => two_square)

/-- The old caller module still supplies the real zero outgoing-boundary chart at degree zero. -/
example : IsZero (natChain.boundaryFrom 0) :=
  (isZero_zero _).of_iso natChain.boundaryFromZeroIso

/-- Its successor image remains the nonzero multiplication-by-two image. -/
example :
    image.ι (natChain.d 1 0)
      ((natChain.boundaryFromSuccToCanonicalImageIso 0).hom
        (factorThruImage (natChain.dFrom 1) (1 : R))) = (2 : R) := by
  have h := congrArg (fun f : natChain.boundaryFrom 1 ⟶ M =>
    f (factorThruImage (natChain.dFrom 1) (1 : R)))
    (natChain.boundaryFromSuccToCanonicalImageIso_hom_ι 0)
  have hn := (ComplexShape.down ℕ).next_eq' (chainComplexSuccRel 0)
  change image.ι (natChain.d 1 0)
      ((natChain.boundaryFromSuccToCanonicalImageIso 0).hom
        (factorThruImage (natChain.dFrom 1) (1 : R))) =
    (image.ι (natChain.dFrom 1) (factorThruImage (natChain.dFrom 1) (1 : R))) at h
  rw [h]
  have hf := congrArg (fun f : M ⟶ M => f (1 : R)) (image.fac (natChain.dFrom 1))
  change image.ι (natChain.dFrom 1) (factorThruImage (natChain.dFrom 1) (1 : R)) =
    natChain.dFrom 1 (1 : R) at hf
  rw [hf]
  change natChain.d 1 ((ComplexShape.down ℕ).next 1) (1 : R) = 2
  rw [hn]
  simp [natChain, ChainComplex.of_d, scalar_apply]

end OldNatCaller

end BoundaryCoefficientIntegerClients

end
