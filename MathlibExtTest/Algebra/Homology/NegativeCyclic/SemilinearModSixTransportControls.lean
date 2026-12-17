/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.SemilinearShiftScalarObstruction
public import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Nonidentity ring-map controls for actual semilinear Roos transport

The ring map $\sigma:\mathbb Z\to\mathbb Z/6$ is reduction modulo
six, and the coefficient map is the same actual semilinear reduction.
Both original shift towers use the fixed common carrier universe zero.
Their native Roos transport is the actual common-category construction.

The transported class of coefficient three is nonzero, while scalar two
kills it through the native restricted target action. The actual nonzero
source class of coefficient six maps to zero, so the semilinear Roos map
is not injective. These controls detect both the nonidentity ring map
and its zero-divisor target, without assumed class or transport outcomes.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.NegativeCyclic

/-- **Actual nonidentity coefficient ring map to the six-element ring.**

The ring map $\sigma:\mathbb Z\to\mathbb Z/6$ is the original
integer cast, with its native additive and multiplicative equations.

Source: derived here. -/
def semilinearModSixRingMap : ℤ →+* ZMod 6 where
  toFun := fun n => (n : ZMod 6)
  map_one' := by norm_num
  map_mul' := Int.cast_mul
  map_zero' := by norm_num
  map_add' := Int.cast_add

/-- **Actual semilinear coefficient reduction over the original ring map.**

The coefficient map is $m\mapsto\sigma(m)$ and satisfies
$f(rm)=\sigma(r)f(m)$ by the actual ring-map multiplication equation.

Source: derived here. -/
def semilinearModSixCoefficient : ℤ →ₛₗ[semilinearModSixRingMap] ZMod 6 where
  toFun := semilinearModSixRingMap
  map_add' := semilinearModSixRingMap.map_add
  map_smul' := by
    intro r m
    change semilinearModSixRingMap (r * m) =
      semilinearModSixRingMap r * semilinearModSixRingMap m
    exact semilinearModSixRingMap.map_mul r m

/-- **Actual fixed common-carrier source shift diagram.**

The source is the original integer direct-sum shift tower followed by
the native carrier lift at height zero.

Source: derived here. -/
abbrev semilinearModSixSourceTower :=
  moduleDirectSumShiftTower ℤ ℤ ⋙ ModuleCat.uliftFunctor.{0, 0} ℤ

/-- **Actual fixed common-carrier target shift diagram.**

The target is the original six-element-ring shift tower followed by the
native carrier lift at the same fixed height zero.

Source: derived here. -/
abbrev semilinearModSixTargetTower :=
  moduleDirectSumShiftTower (ZMod 6) (ZMod 6) ⋙ ModuleCat.uliftFunctor.{0, 0} (ZMod 6)

/-- **Actual semilinearly transported original coefficient class.**

The class $t_m$ is the actual native Roos transport of the original
lifted integer coefficient class. It belongs to the target cokernel
viewed through native restriction along the original ring map.

Source: derived here. -/
def semilinearModSixTransportedClass (m : ℤ) :
    (ModuleCat.restrictScalars semilinearModSixRingMap).obj
      (sequentialLimOne semilinearModSixTargetTower) :=
  semilinearShiftRoosMap semilinearModSixRingMap semilinearModSixCoefficient
    (show sequentialLimOne semilinearModSixSourceTower from
      moduleDirectSumShiftLiftedRoosClass ℤ m)

/-- **The original coefficient ring map is not injective.**

The actual map sends the nonzero integer six to zero. This distinguishes
it from identity ring transport in the original coefficient world.

Source: derived here. -/
theorem semilinearModSixRingMap_not_injective :
    ¬ Function.Injective semilinearModSixRingMap := by
  intro h
  have hs : semilinearModSixRingMap 6 = semilinearModSixRingMap 0 := by norm_num
  have := h hs
  norm_num at this

/-- **Genuine nonzero transported coefficient-three Roos class.**

The actual transported class $t_3$ is nonzero because its original
reduced coefficient is the nonzero element three of $\mathbb Z/6$.

Source: derived here. -/
theorem semilinearModSixTransportedClass_three_ne_zero :
    semilinearModSixTransportedClass 3 ≠ 0 := by
  apply semilinearShiftRoosClass_map_ne_zero
  norm_num [semilinearModSixCoefficient, semilinearModSixRingMap]

/-- **Scalar two kills the actual nonzero transported class.**

The restricted target action satisfies $2t_3=0$ because the original
reduced coefficient obeys $\sigma(2)f(3)=2\cdot3=0$ in $\mathbb Z/6$.
The class is the actual native Roos transport, not an assumed torsion witness.

Source: derived here. -/
theorem semilinearModSixTransportedClass_two_three :
    (2 : ℤ) • semilinearModSixTransportedClass 3 = 0 := by
  have h := semilinearShiftRoosClass_scalar_zero semilinearModSixRingMap
    semilinearModSixCoefficient 2 3 (by
      norm_num [semilinearModSixRingMap, semilinearModSixCoefficient])
  simpa only [semilinearModSixTransportedClass, map_smul] using h

/-- **Actual coefficient-six source class maps to zero.**

The original native transport sends the lifted integer class of six to
zero because its original target coefficient reduces to zero.

Source: derived here. -/
theorem semilinearModSixTransportedClass_six_zero :
    semilinearModSixTransportedClass 6 = 0 := by
  apply (semilinearShiftRoosClass_map_eq_zero_iff
    semilinearModSixRingMap semilinearModSixCoefficient 6).2
  norm_num [semilinearModSixRingMap, semilinearModSixCoefficient]

/-- **The actual original integer coefficient-six class is nonzero.**

Before semilinear transport, the original lifted integer class of six is
nonzero by the actual finite-support coefficient zero criterion.

Source: derived here. -/
theorem semilinearModSixSourceClass_six_ne_zero :
    (show sequentialLimOne semilinearModSixSourceTower from
      moduleDirectSumShiftLiftedRoosClass ℤ 6) ≠ 0 := by
  intro h
  have hs := (moduleDirectSumShiftLiftedRoosClass_eq_zero_iff ℤ (6 : ℤ)).1 h
  norm_num at hs

end CochainComplex.NegativeCyclic
