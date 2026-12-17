/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Data.ZMod.Basic
import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckOrdinaryFiveTerm
import Mathlib.Tactic

/-!
# An integral residue witness for the second-unit abutment

The two identity coefficients on \(\mathbb Z/3\) give a nonzero class in the
iterated degree-zero derived target. Its reader uses the computed ordinary
composition Iso. The same client checks the actual second unit and the
ordinary initial five-term edge without an assumed comparison Iso.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace GrothendieckSecondUnitIntegerTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ (ZMod 3)
local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard C

private theorem hA (J : C) [Injective J] (p : ℕ) :
    IsZero (((𝟭 C).rightDerived (p + 1)).obj ((𝟭 C).obj J)) :=
  Functor.isZero_rightDerived_obj_injective_succ (𝟭 C) p J

private abbrev V : C := Functor.nativeGrothendieckFiveTermTarget (𝟭 C) (𝟭 C) A 0

private abbrev e : V ≅ A :=
  (Functor.nativeGrothendieckOrdinaryCompositionIso (𝟭 C) (𝟭 C) hA A 0).symm ≪≫
    (((𝟭 C) ⋙ (𝟭 C)).rightDerivedZeroIsoSelf).app A

private def z : V := e.inv (1 : ZMod 3)

/-- **Decoded iterated target class.** The class constructed through the
computed ordinary-composition Iso is sent to one modulo three.

Source: derived here. -/
private theorem decode : e.hom z = (1 : ZMod 3) := by
  have h := ConcreteCategory.congr_hom e.inv_hom_id (1 : ZMod 3)
  simpa only [z, ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

/-- **Nonzero iterated target.** The decoded residue proves that the
class in the original iterated derived target is nonzero.

Source: derived here. -/
private theorem z_ne_zero : z ≠ 0 := by
  intro hz
  have h := congrArg (fun x => e.hom x) hz
  rw [decode, map_zero] at h
  norm_num at h

private theorem e_injective : Function.Injective e.hom :=
  (ModuleCat.mono_iff_injective e.hom).mp inferInstance

/-- **Three-torsion in the iterated target.** The computed reader is
integral linear and therefore transports scalar-three annihilation.

Source: derived here. -/
private theorem three_smul_z : (3 : ℤ) • z = 0 := by
  apply e_injective
  have h : e.hom ((3 : ℤ) • z) = (3 : ℤ) • e.hom z := e.hom.hom.map_smul _ _
  rw [h, decode, map_zero]
  norm_num

/-- **Scalar-two nonvanishing.** Twice the iterated-target class has
decoded residue two and therefore remains nonzero.

Source: derived here. -/
private theorem two_smul_z_ne_zero : (2 : ℤ) • z ≠ 0 := by
  intro hz
  have h := congrArg (fun x => e.hom x) hz
  have hlin : e.hom ((2 : ℤ) • z) = (2 : ℤ) • e.hom z := e.hom.hom.map_smul _ _
  rw [hlin, decode, map_zero] at h
  norm_num at h

example : e.hom z = (1 : ZMod 3) := decode
example : z ≠ 0 := z_ne_zero
example : (3 : ℤ) • z = 0 := three_smul_z
example : (2 : ℤ) • z ≠ 0 := two_smul_z_ne_zero

/-- **Actual second-unit invertibility.** The canonical unit is evaluated
on the same chosen first coefficient resolution used by the comparison.

Source: derived here. -/
example : IsIso ((𝟭 C).rightDerivedFunctorPlusUnith.app
    (Functor.nativeGrothendieckFirstCoefficientModel (𝟭 C) A)) :=
  Functor.nativeGrothendieckSecondUnit_isIso (𝟭 C) (𝟭 C) hA A

/-- **Computed ordinary-composition forward map.** The earned Iso has
the canonical comparison, rather than a chosen target map, as its hom.

Source: derived here. -/
example : (Functor.nativeGrothendieckOrdinaryCompositionIso (𝟭 C) (𝟭 C) hA A 0).hom =
    Functor.nativeGrothendieckOrdinaryCompositionComparison (𝟭 C) (𝟭 C) A 0 := rfl

/-- **Ordinary initial exactness.** The five-term row has ordinary
composite degree-one abutment and retains its native exactness.

Source: derived here. -/
example : (Functor.nativeGrothendieckOrdinaryFiveTermInitialRow
    (𝟭 C) (𝟭 C) hA A).Exact :=
  Functor.nativeGrothendieckOrdinaryFiveTermInitialRow_exact (𝟭 C) (𝟭 C) hA A

end GrothendieckSecondUnitIntegerTests
