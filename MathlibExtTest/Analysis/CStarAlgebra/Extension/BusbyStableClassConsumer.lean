/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.Analysis.CStarAlgebra.Extension.Busby
import MathlibExt.Analysis.CStarAlgebra.Extension.StableClass

/-!
The zero Busby extension of the nonzero scalar algebra retains nonzero quotient and ideal
coordinates. Stable-class tests use exactly the original coherent-fold inputs `S,hS`;
they construct classes of Busby maps and do not assume an output monoid certificate.
-/

noncomputable section

namespace MathlibExtTest.BusbyStableClassConsumer

open CStarExtension
open scoped CStarAlgebra MultiplierAlgebra

attribute [local instance] CStarExtension.outerCStarAlgebra

private def zeroBusby : BusbyMap (A := ℂ) (B := ℂ) := 0

private def scalarPair (a b : ℂ) : BusbyPullback zeroBusby :=
  NonUnitalCStarPullback.mk zeroBusby
    (outerQuotientMap (A := ℂ)).toNonUnitalStarAlgHom a
    (DoubleCentralizer.coeHom (𝕜 := ℂ) b) (by
      change (0 : OuterMultiplier ℂ) = outerQuotientMap (DoubleCentralizer.coeHom (𝕜 := ℂ) b)
      rw [outerQuotientMap_coe])

private def zeroExtension : CStarExtension ℂ ℂ := ofBusby zeroBusby

example : NonUnitalCStarAlgebra (BusbyPullback zeroBusby) := inferInstance

example :
    zeroExtension.quotient (scalarPair (1 + Complex.I) (2 - Complex.I)) =
      1 + Complex.I := by
  change (ofBusby zeroBusby).quotient (scalarPair (1 + Complex.I) (2 - Complex.I)) =
    1 + Complex.I
  exact (ofBusby_quotient zeroBusby (scalarPair (1 + Complex.I) (2 - Complex.I))).trans rfl

example :
    NonUnitalCStarPullback.fst zeroBusby
        (outerQuotientMap (A := ℂ)).toNonUnitalStarAlgHom
        (zeroExtension.inclusion (2 - Complex.I)) = 0 ∧
      NonUnitalCStarPullback.snd zeroBusby
        (outerQuotientMap (A := ℂ)).toNonUnitalStarAlgHom
        (zeroExtension.inclusion (2 - Complex.I)) =
          DoubleCentralizer.coeHom (𝕜 := ℂ) (2 - Complex.I) := by
  have hi : zeroExtension.inclusion (2 - Complex.I) =
      pullbackInclusion zeroBusby (2 - Complex.I) :=
    ofBusby_inclusion zeroBusby (2 - Complex.I)
  constructor
  · rw [hi]
    exact pullbackInclusion_fst zeroBusby (2 - Complex.I)
  · rw [hi]
    exact pullbackInclusion_snd zeroBusby (2 - Complex.I)

example : zeroExtension.busby (1 + Complex.I) = 0 := by
  change (ofBusby zeroBusby).busby (1 + Complex.I) = 0
  rw [ofBusby_busby]
  rfl

section StableClasses

variable {B : Type*} [NonUnitalCStarAlgebra B]
variable (S : StableSumData ℂ B) (hS : S.IsCoherent)

example : AddCommMonoid (StableClass S hS) := inferInstance

example : StableClass.mk S hS (0 : BusbyHom ℂ B) = (0 : StableClass S hS) :=
  StableClass.mk_eq_zero_of_trivial S hS zero_is_trivial

example (tau : BusbyHom ℂ B) :
    StableClass.add S hS (StableClass.mk S hS tau) (StableClass.zero S hS) =
      StableClass.mk S hS tau := by
  change StableClass.mk S hS tau + (0 : StableClass S hS) = StableClass.mk S hS tau
  exact add_zero _

example :
    StableClass.mk S hS (0 : BusbyHom ℂ B) + StableClass.mk S hS (0 : BusbyHom ℂ B) =
      (0 : StableClass S hS) := by
  have hz : StableClass.mk S hS (0 : BusbyHom ℂ B) = (0 : StableClass S hS) :=
    StableClass.mk_eq_zero_of_trivial S hS zero_is_trivial
  simpa only [hz] using (zero_add (0 : StableClass S hS))

end StableClasses

end MathlibExtTest.BusbyStableClassConsumer
