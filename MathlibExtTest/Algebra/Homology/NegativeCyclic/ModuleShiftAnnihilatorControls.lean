/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ModuleDirectSumShiftNaturality
public import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Actual arbitrary-module scalar-annihilator and coefficient-kernel controls

Use the $\mathbb Z$-module $M=(\mathbb Z/6)\oplus\mathbb Z$.
The original coefficient map into the shift Roos cokernel is injective,
so the classes of $(3,0)$ and $(0,1)$ are nonzero. Scalar two kills the
first class and does not kill the second. Projection to the integer
summand kills exactly the torsion-only coefficient class among these controls.

These classes are built from the original module-valued direct-sum shift
and actual native Roos maps. Their properties follow from the exact
coefficient annihilator and coefficient-morphism kernel criteria.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CochainComplex.NegativeCyclic

/-- **Actual nonzero torsion coefficient in the mixed module.**

The coefficient $(3,0)$ is nonzero in $(\mathbb Z/6)\oplus\mathbb Z$.
It is the original input vector for the native shift Roos class.

Source: derived here. -/
theorem moduleShift_torsion_coefficient_ne_zero :
    ((3 : ZMod 6), (0 : ℤ)) ≠ 0 := by
  intro h
  have h₁ := congrArg Prod.fst h
  norm_num at h₁

/-- **Actual nonzero torsion coefficient gives a genuine module-valued Roos class.**

The native original class of $(3,0)$ is nonzero by injectivity of the
actual arbitrary-module coefficient-class map.

Source: derived here. -/
theorem moduleShift_torsion_class_ne_zero :
    moduleDirectSumShiftRoosClass ℤ (ZMod 6 × ℤ) (3, 0) ≠ 0 :=
  moduleDirectSumShiftRoosClass_ne_zero ℤ (ZMod 6 × ℤ) (3, 0)
    moduleShift_torsion_coefficient_ne_zero

/-- **Scalar two kills the actual torsion-only native class.**

The original module coefficient satisfies $2(3,0)=0$, and therefore
scalar two kills its actual native shift Roos class.

Source: derived here. -/
theorem moduleShift_two_torsion_class :
    (2 : ℤ) • moduleDirectSumShiftRoosClass ℤ (ZMod 6 × ℤ) (3, 0) = 0 := by
  apply (moduleDirectSumShiftRoosClass_smul_eq_zero_iff ℤ (ZMod 6 × ℤ) 2 (3, 0)).2
  ext <;> norm_num

/-- **Scalar two does not kill the actual integer-summand native class.**

The original module coefficient has $2(0,1)=(0,2)\ne0$, so the exact
annihilator criterion proves that scalar two does not kill its native
shift Roos class.

Source: derived here. -/
theorem moduleShift_two_integer_class_ne_zero :
    (2 : ℤ) • moduleDirectSumShiftRoosClass ℤ (ZMod 6 × ℤ) (0, 1) ≠ 0 := by
  intro h
  have hcoeff := (moduleDirectSumShiftRoosClass_smul_eq_zero_iff ℤ (ZMod 6 × ℤ)
    2 (0, 1)).1 h
  have h₂ := congrArg Prod.snd hcoeff
  norm_num at h₂

/-- **Actual integer projection kills the torsion-only native coefficient class.**

In the fixed common lifted module category, the native Roos morphism
of the original linear projection $(x,n)\mapsto n$ kills the actual
lifted class of $(3,0)$, whose down-readout is the original coefficient
vector. Its original projected coefficient is zero.

Source: derived here. -/
theorem moduleShift_integer_projection_torsion_class :
    CategoryTheory.Limits.sequentialLimOneMap
        (moduleDirectSumShiftTowerMap ℤ (LinearMap.snd ℤ (ZMod 6) ℤ))
        (moduleDirectSumShiftLiftedRoosClass ℤ ((3 : ZMod 6), (0 : ℤ))) = 0 := by
  apply (moduleDirectSumShiftRoosClass_map_eq_zero_iff ℤ
    (LinearMap.snd ℤ (ZMod 6) ℤ) (3, 0)).2
  rfl

end CochainComplex.NegativeCyclic
