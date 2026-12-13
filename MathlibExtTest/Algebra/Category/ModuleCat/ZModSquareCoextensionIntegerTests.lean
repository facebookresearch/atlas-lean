/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ZModCoextensionRationalCircle
public import MathlibExt.Algebra.Category.ModuleCat.ZModSquareCoextension
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Integer-restriction regressions for square-quotient coextension

The original fraction character in degree one gives a native cycle class
before the right-derived comparison or the residue reader. Its readout is
one for `ℤ → ℤ/(n²)`. Restriction to integer modules preserves that class.

The cases `n = 2` and `n = 3` have nonzero image differentials and nonzero
first-derived classes. Multiplication by `n` kills the class, while scalar
two changes it for `n = 3`. The original nonzero torsion classes also prove
that the restricted first-derived modules are not flat over `ℤ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ModuleCat.ZModCoextension

namespace ZModSquareCoextensionIntegerTests

abbrev integerRestriction (n : ℕ) : SquareCategory n ⥤ IntegerCategory :=
  ModuleCat.restrictScalars (Int.castRingHom (ZMod (n * n)))

/-- The integer restriction of the residue has its usual integer scalar action. -/
def integerResidueMap (n : ℕ) : (integerRestriction n).obj (residue n) ⟶ coefficient n :=
  ModuleCat.ofHom (X := (integerRestriction n).obj (residue n)) (Y := coefficient n)
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r x
        rw [ModuleCat.restrictScalars.smul_def, ModuleCat.restrictScalars.smul_def]
        change squareReduction n (r : ZMod (n * n)) * (x : ZMod n) = r • (x : ZMod n)
        rw [map_intCast]
        exact (zsmul_eq_mul r x).symm }

def integerResidueIso (n : ℕ) : (integerRestriction n).obj (residue n) ≅ coefficient n :=
  (LinearEquiv.ofBijective (integerResidueMap n).hom
    ⟨Function.injective_id, Function.surjective_id⟩).toModuleIso

abbrev ordinaryCoefficient (n : ℕ) : IntegerCategory :=
  (integerRestriction n).obj (((squareCoextension n).rightDerived 1).obj (coefficient n))

def integerReader (n : ℕ) (hn : 0 < n) : ordinaryCoefficient n ≅ coefficient n :=
  (integerRestriction n).mapIso (rightDerivedOneSquareIso n hn) ≪≫ integerResidueIso n

/-- The cycle comes from the original coextension character, before the value reader. -/
def originalCycleMap (n : ℕ) :
    regular (n * n) ⟶ (squareCoextendedCocomplex n).cycles 1 :=
  (squareCoextendedCocomplex n).liftCycles (coextensionCharacter (n * n)) 2 (by simp)
    (by simp [squareCoextendedCocomplex])

def originalHomologyClassMap (n : ℕ) :
    regular (n * n) ⟶ (squareCoextendedCocomplex n).homology 1 :=
  originalCycleMap n ≫ (squareCoextendedCocomplex n).homologyπ 1

/-- Native injective-resolution transport carries that same cycle class to `R¹`. -/
def originalClassMap (n : ℕ) (hn : 0 < n) :
    regular (n * n) ⟶ ((squareCoextension n).rightDerived 1).obj (coefficient n) :=
  originalHomologyClassMap n ≫
    ((rationalInjectiveResolution n hn).isoRightDerivedObj (squareCoextension n) 1).inv

/-- The first-derived reader retains the original character and cokernel projection. -/
theorem originalHomologyClassMap_reader (n : ℕ) (hn : 0 < n) :
    originalHomologyClassMap n ≫ (squareCoextendedHomologyOneIso n hn).hom =
      squareReductionMap n := by
  let K := squareCoextendedCocomplex n
  let B := squareCoextendedDegreeOne n
  let e := squareCoextendedDegreeOneIso n
  let E := termIso (n * n) (Nat.mul_pos hn hn)
  let q := squareCoextensionCokernelIso n hn
  let tail := B.opcyclesIsoCokernel.hom ≫ q.hom ≫ (squareCokernelIso n).hom
  have he₂ : e.hom.τ₂ = 𝟙 ((squareCoextension n).obj rationalCircle) := by
    simp [e, squareCoextendedDegreeOneIso]
  have hπ : K.homologyπ 1 ≫
      (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom ≫
        (ShortComplex.homologyMapIso e).hom ≫ B.homologyι = K.iCycles 1 ≫ B.pOpcycles := by
    simp only [ShortComplex.homologyMapIso_hom,
      HomologicalComplex.π_homologyIsoSc'_hom_assoc, ShortComplex.π_homologyMap_ι,
      he₂, Category.id_comp, Category.assoc, HomologicalComplex.cyclesIsoSc'_hom_iCycles_assoc]
  have he : (squareCoextendedHomologyOneIso n hn).hom =
      (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom ≫
        (ShortComplex.homologyMapIso e).hom ≫ B.homologyι ≫ tail := by
    simp only [squareCoextendedHomologyOneIso, Iso.trans_hom,
      Category.assoc] <;> rfl
  have hc : originalCycleMap n ≫ K.iCycles 1 = coextensionCharacter (n * n) :=
    K.liftCycles_i _ _ _ _
  have hB : B.pOpcycles ≫ B.opcyclesIsoCokernel.hom =
      cokernel.π ((squareCoextension n).map (rationalScalar (n : ℤ))) := by
    simp only [ShortComplex.opcyclesIsoCokernel, ShortComplex.p_descOpcycles]
  have hq : cokernel.π ((squareCoextension n).map (rationalScalar (n : ℤ))) ≫ q.hom =
      E.hom ≫ cokernel.π (regularScalar (n * n) (n : ℤ)) := by
    change cokernel.π _ ≫ cokernel.map _ _ E.hom E.hom _ = _
    rw [cokernel.map, cokernel.π_desc]
  have hE : coextensionCharacter (n * n) = E.inv := rfl
  change originalCycleMap n ≫ K.homologyπ 1 ≫ (squareCoextendedHomologyOneIso n hn).hom = _
  rw [he]
  calc
    _ = (originalCycleMap n ≫ (K.homologyπ 1 ≫
        (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom ≫
          (ShortComplex.homologyMapIso e).hom ≫ B.homologyι)) ≫ tail := by
      simp only [Category.assoc]
    _ = (originalCycleMap n ≫ (K.iCycles 1 ≫ B.pOpcycles)) ≫ tail := by rw [hπ]
    _ = ((originalCycleMap n ≫ K.iCycles 1) ≫ B.pOpcycles) ≫ tail :=
      congrArg (fun f => f ≫ tail) ((Category.assoc _ _ _).symm)
    _ = (coextensionCharacter (n * n) ≫ B.pOpcycles) ≫ tail := by rw [hc]
    _ = coextensionCharacter (n * n) ≫
        (B.pOpcycles ≫ B.opcyclesIsoCokernel.hom) ≫ q.hom ≫ (squareCokernelIso n).hom := by
      simp only [tail, Category.assoc]
    _ = coextensionCharacter (n * n) ≫ cokernel.π _ ≫ q.hom ≫ (squareCokernelIso n).hom := by
      rw [hB]
    _ = coextensionCharacter (n * n) ≫ (cokernel.π _ ≫ q.hom) ≫
        (squareCokernelIso n).hom := by simp only [Category.assoc]
    _ = coextensionCharacter (n * n) ≫ E.hom ≫ cokernel.π _ ≫
        (squareCokernelIso n).hom := by rw [hq]
    _ = cokernel.π _ ≫ (squareCokernelIso n).hom := by rw [hE, Iso.inv_hom_id_assoc]
    _ = squareReductionMap n := squareCokernelIso_π n

theorem originalClassMap_reader (n : ℕ) (hn : 0 < n) :
    originalClassMap n hn ≫ (rightDerivedOneSquareIso n hn).hom = squareReductionMap n := by
  simp only [originalClassMap, rightDerivedOneSquareIso, Iso.trans_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  exact originalHomologyClassMap_reader n hn

/-- The original unit character gives the regression class, before the integer reader. -/
def originalClass (n : ℕ) (hn : 0 < n) : ordinaryCoefficient n :=
  originalClassMap n hn (1 : ZMod (n * n))

def doubledClass (n : ℕ) (hn : 0 < n) : ordinaryCoefficient n :=
  originalClassMap n hn (2 : ZMod (n * n))

theorem originalClass_readout (n : ℕ) (hn : 0 < n) :
    (integerReader n hn).hom (originalClass n hn) = 1 := by
  have h := ConcreteCategory.congr_hom (originalClassMap_reader n hn) (1 : ZMod (n * n))
  change (rightDerivedOneSquareIso n hn).hom (originalClassMap n hn 1) = squareReduction n 1 at h
  change (rightDerivedOneSquareIso n hn).hom (originalClassMap n hn 1) = 1
  simpa only [map_one] using h

theorem doubledClass_readout (n : ℕ) (hn : 0 < n) :
    (integerReader n hn).hom (doubledClass n hn) = 2 := by
  have h := ConcreteCategory.congr_hom (originalClassMap_reader n hn) (2 : ZMod (n * n))
  change (rightDerivedOneSquareIso n hn).hom (originalClassMap n hn 2) = squareReduction n 2 at h
  change (rightDerivedOneSquareIso n hn).hom (originalClassMap n hn 2) = 2
  simpa only [map_ofNat] using h

/-- The doubled representative is the actual integer scalar-two action on the same class. -/
theorem doubledClass_eq_two_smul (n : ℕ) (hn : 0 < n) :
    doubledClass n hn = (2 : ℤ) • originalClass n hn := by
  rw [ModuleCat.restrictScalars.smul_def]
  change originalClassMap n hn (2 : ZMod (n * n)) =
    (2 : ZMod (n * n)) • originalClassMap n hn 1
  simpa only [smul_eq_mul, mul_one] using
    (originalClassMap n hn).hom.map_smul (2 : ZMod (n * n)) (1 : ZMod (n * n))

/-- The original multiplication-by-`n` map is a boundary and kills the same class map. -/
theorem wrongCoefficientMap_kills_class (n : ℕ) (hn : 0 < n) :
    regularScalar (n * n) (n : ℤ) ≫ originalClassMap n hn = 0 := by
  apply (cancel_mono (rightDerivedOneSquareIso n hn).hom).1
  rw [Category.assoc, originalClassMap_reader, squareScalar_reduction, zero_comp]

theorem originalClass_integer_torsion (n : ℕ) (hn : 0 < n) :
    (n : ℤ) • originalClass n hn = 0 := by
  rw [ModuleCat.restrictScalars.smul_def]
  change ((n : ℤ) : ZMod (n * n)) • originalClassMap n hn 1 = 0
  have h := ConcreteCategory.congr_hom (wrongCoefficientMap_kills_class n hn)
    (1 : ZMod (n * n))
  change originalClassMap n hn (((n : ℤ) : ZMod (n * n)) * 1) = 0 at h
  exact ((originalClassMap n hn).hom.map_smul
    ((n : ℤ) : ZMod (n * n)) (1 : ZMod (n * n))).symm.trans h

theorem originalClass_two_ne_zero : originalClass 2 (by decide) ≠ 0 := by
  intro h
  have hr := congrArg (integerReader 2 (by decide)).hom h
  rw [originalClass_readout, map_zero] at hr
  exact (by decide : (1 : ZMod 2) ≠ 0) hr

theorem originalClass_three_ne_zero : originalClass 3 (by decide) ≠ 0 := by
  intro h
  have hr := congrArg (integerReader 3 (by decide)).hom h
  rw [originalClass_readout, map_zero] at hr
  exact (by decide : (1 : ZMod 3) ≠ 0) hr

theorem doubledClass_two_zero : doubledClass 2 (by decide) = 0 := by
  apply (integerReader 2 (by decide)).toLinearEquiv.injective
  change (integerReader 2 (by decide)).hom (doubledClass 2 (by decide)) =
    (integerReader 2 (by decide)).hom 0
  rw [doubledClass_readout, map_zero]
  decide

theorem doubledClass_three_changes : doubledClass 3 (by decide) ≠ originalClass 3 (by decide) := by
  intro h
  have hr := congrArg (integerReader 3 (by decide)).hom h
  rw [doubledClass_readout, originalClass_readout] at hr
  exact (by decide : (2 : ZMod 3) ≠ 1) hr

theorem imageDifferential_two_ne_zero : (squareCoextension 2).map (rationalScalar 2) ≠ 0 := by
  intro h
  have hs : regularScalar 4 2 = 0 := by
    apply (cancel_epi (termIso 4 (by decide)).hom).1
    rw [← termIso_integerScalar, h, zero_comp, comp_zero]
  have hr := ConcreteCategory.congr_hom hs (1 : ZMod 4)
  change (2 : ZMod 4) = 0 at hr
  exact (by decide : (2 : ZMod 4) ≠ 0) hr

theorem imageDifferential_three_ne_zero : (squareCoextension 3).map (rationalScalar 3) ≠ 0 := by
  intro h
  have hs : regularScalar 9 3 = 0 := by
    apply (cancel_epi (termIso 9 (by decide)).hom).1
    rw [← termIso_integerScalar, h, zero_comp, comp_zero]
  have hr := ConcreteCategory.congr_hom hs (1 : ZMod 9)
  change (3 : ZMod 9) = 0 at hr
  exact (by decide : (3 : ZMod 9) ≠ 0) hr

theorem ordinaryCoefficient_two_not_flat : ¬ Module.Flat ℤ (ordinaryCoefficient 2) := by
  intro h
  letI : Module.Flat ℤ (ordinaryCoefficient 2) := h
  have hs : IsSMulRegular (ordinaryCoefficient 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular
      (isRegular_iff_ne_zero.mpr (by decide : (2 : ℤ) ≠ 0))
  exact originalClass_two_ne_zero (hs (by simpa using originalClass_integer_torsion 2 (by decide)))

theorem ordinaryCoefficient_three_not_flat : ¬ Module.Flat ℤ (ordinaryCoefficient 3) := by
  intro h
  letI : Module.Flat ℤ (ordinaryCoefficient 3) := h
  have hs : IsSMulRegular (ordinaryCoefficient 3) (3 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular
      (isRegular_iff_ne_zero.mpr (by decide : (3 : ℤ) ≠ 0))
  exact originalClass_three_ne_zero (hs (by simpa using originalClass_integer_torsion 3 (by decide)))

end ZModSquareCoextensionIntegerTests
