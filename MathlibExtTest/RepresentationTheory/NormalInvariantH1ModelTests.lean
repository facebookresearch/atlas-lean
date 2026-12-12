/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.NormalSubgroupDerivedInvariants
import MathlibExt.RepresentationTheory.CompositeInvariants
import MathlibExt.RepresentationTheory.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Data.ZMod.Basic

/-!
# The actual normal-subgroup H1 model and quotient action

The normal subgroup is the kernel of C4→C2. Its preformed F2² character sends
the subgroup generator 2 to (1,1). The actual restricted injective model and
normal-invariant comparison give a nonzero derived vector with that native
H1 reader. Both quotient actions were proved from conjugation and coefficient
maps; they are exercised here before the comparison's value is used.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits groupCohomology

namespace NormalInvariantH1ModelTests

private abbrev k := ZMod 2
private abbrev G := Multiplicative (ZMod 4)
private abbrev V := k × k
private abbrev M : Rep k G := Rep.trivial k G V
private def q : G →* Multiplicative k where
  toFun g := Multiplicative.ofAdd ((ZMod.castHom (by decide : 2 ∣ 4) k) g.toAdd)
  map_one' := by change (ZMod.castHom (by decide : 2 ∣ 4) k) 0 = 0; exact map_zero _
  map_mul' a b := by
    change (ZMod.castHom (by decide : 2 ∣ 4) k) (a.toAdd + b.toAdd) = _
    exact map_add _ _ _
private abbrev N := q.ker
private abbrev Q := G ⧸ N
private abbrev MN : Rep k N := Rep.res N.subtype M
private instance extM : HasExt.{0} (Rep.{0} k G) := hasExt_of_enoughInjectives _
private instance extN : HasExt.{0} (Rep.{0} k N) := hasExt_of_enoughInjectives _
private def nunit : N := ⟨Multiplicative.ofAdd (2 : ZMod 4), by decide⟩
private def residueOnN : N →* Multiplicative k where
  toFun n := Multiplicative.ofAdd ((n.val.toAdd.val / 2 : ℕ) : k)
  map_one' := by decide
  map_mul' := by decide
private def character : Additive N →+ V where
  toFun n := (residueOnN n.toMul).toAdd • (1, 1 : V)
  map_zero' := zero_smul _ _
  map_add' a b := by
    change (residueOnN (a.toMul * b.toMul)).toAdd • (1, 1 : V) = _
    rw [residueOnN.map_mul]
    exact add_smul _ _ _
private def cocycle : cocycles₁ MN := (cocycles₁IsoOfIsTrivial MN).inv character
private def nativeClass : H1 MN := H1π MN cocycle
private def nativeReader (x : H1 MN) : V := (H1IsoOfIsTrivial MN).hom x (Additive.ofMul nunit)
private theorem native_value : nativeReader nativeClass = (1, 1) := by
  rw [nativeReader, nativeClass, H1IsoOfIsTrivial_H1π_apply_apply]
  change (1 : k) • (1, 1 : V) = (1, 1)
  exact one_smul _ _
private theorem native_nonzero : nativeClass ≠ 0 := by
  intro hz
  have h := congrArg nativeReader hz
  rw [native_value] at h
  have h0 : nativeReader 0 = 0 := by simp only [nativeReader, map_zero]; rfl
  rw [h0] at h
  exact (by decide : (1, 1 : V) ≠ 0) h

private abbrev Inner : Rep.{0} k G ⥤ Rep.{0} k Q := Rep.quotientToInvariantsFunctor (k := k) N
private abbrev D := (Inner.rightDerived 1).obj M
private def comparison : D ≅ quotientSubgroupH1 M N := Rep.rightDerivedQuotientInvariantsH1RepIso N M
private def derivedVector : D.V := comparison.inv.hom nativeClass
private theorem comparison_value : comparison.hom.hom derivedVector = nativeClass := by
  have h := congrArg (fun f => f.hom nativeClass) comparison.inv_hom_id
  exact h
private theorem derived_nonzero : derivedVector ≠ 0 := by
  intro hz
  have h := congrArg (fun x => comparison.hom.hom x) hz
  rw [comparison_value, comparison.hom.hom.map_zero] at h
  exact native_nonzero h
private def actualRestrictedI := Rep.restrictedInjectiveResolution (k := k) N M

example : nativeReader nativeClass = (1, 1) := native_value
example : nativeClass ≠ 0 := native_nonzero
example (g : Q) : D.ρ g derivedVector = derivedVector := Representation.isTrivial_apply _ _ _
example (g : Q) : (quotientSubgroupH1 M N).ρ g nativeClass = nativeClass :=
  Representation.isTrivial_apply _ _ _
example : nativeReader (comparison.hom.hom derivedVector) = (1, 1) := by
  rw [comparison_value]
  exact native_value
example : derivedVector ≠ 0 := derived_nonzero
example (n : ℕ) : Injective (actualRestrictedI.cocomplex.X n) := actualRestrictedI.injective n

private def nestedUnit : (M.ρ.quotientToInvariants N).invariants :=
  ⟨⟨(1, 1), fun n => rfl⟩, fun g => QuotientGroup.induction_on g
    (fun h => by apply Subtype.ext; rfl)⟩
example : (Rep.compositeInvariantsLinearEquiv N M nestedUnit).val = (1, 1) := rfl

end NormalInvariantH1ModelTests
