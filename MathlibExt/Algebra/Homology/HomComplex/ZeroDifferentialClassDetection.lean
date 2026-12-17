/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-!
# Original class detection for complexes with zero differentials

Let \(K,L\) be integer cochain complexes in a preadditive category, and
suppose every original differential of both complexes is zero. Then the
native Hom-complex differential vanishes on every cochain. Consequently
the native cocycle-to-class projection is injective in every integer degree.
This conclusion is earned from the two original differential families;
it is not a homology-vanishing or class-isomorphism premise.

In particular, a cocycle with a nonzero original component gives a nonzero
class and, through the existing native homology chart, a nonzero element of
the actual original Hom-complex homology.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CochainComplex.HomComplex

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {K L : CochainComplex C ℤ}
  (hK : ∀ i j : ℤ, K.d i j = 0) (hL : ∀ i j : ℤ, L.d i j = 0)

/-- **Zero original differentials give zero native Hom-complex differential.**
For every pair of integer degrees \(n,m\) and cochain \(z\), the native
formula \(\delta z=z\gg d_L+(-1)^m d_K\gg z\) is zero when both differential
families are zero.

Source: derived here. -/
theorem delta_eq_zero_of_zeroDifferentials (n m : ℤ) (z : Cochain K L n) :
    δ n m z = 0 := by
  ext p q hpq : 1
  change z.v p (p + n) rfl ≫ L.d (p + n) q +
    m.negOnePow • K.d p (p + m - n) ≫
      z.v (p + m - n) q (by rw [hpq, sub_add_cancel]) = 0
  rw [hL, hK, Limits.comp_zero, smul_zero, Limits.zero_comp, add_zero]

/-- **An original cocycle has zero class exactly when it is zero.**
When \(K,L\) have zero differentials, a native coboundary is zero. Thus
the original class projection detects every cocycle in every integer degree.

Source: derived here. -/
theorem mk_eq_zero_iff_of_zeroDifferentials (n : ℤ) (z : Cocycle K L n) :
    CohomologyClass.mk z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have hb := (CohomologyClass.mk_eq_zero_iff z).mp hz
    obtain ⟨m, hm, y, hy⟩ := hb
    apply Subtype.ext
    exact hy.symm.trans (delta_eq_zero_of_zeroDifferentials hK hL m n y)
  · intro hz
    rw [hz]
    exact (CohomologyClass.mkAddMonoidHom K L n).map_zero

/-- **The original class projection is injective for zero-differential complexes.**
In every integer degree, equal native classes have equal original cocycles.

Source: derived here. -/
theorem mk_injective_of_zeroDifferentials (n : ℤ) :
    Function.Injective (CohomologyClass.mk : Cocycle K L n → CohomologyClass K L n) := by
  intro x y h
  apply sub_eq_zero.mp
  apply (mk_eq_zero_iff_of_zeroDifferentials hK hL n (x - y)).mp
  rw [CohomologyClass.mk_sub, h, sub_self]

/-- **A nonzero original cocycle gives a nonzero native class.**
For zero-differential \(K,L\), any original nonzero cocycle in degree \(n\)
survives the existing Hom-complex class quotient.

Source: derived here. -/
theorem mk_ne_zero_of_zeroDifferentials (n : ℤ) (z : Cocycle K L n) (hz : z ≠ 0) :
    CohomologyClass.mk z ≠ 0 := by
  intro h
  exact hz ((mk_eq_zero_iff_of_zeroDifferentials hK hL n z).mp h)

/-- **A nonzero original cocycle gives nonzero actual Hom-complex homology.**
For zero-differential \(K,L\), the inverse of the native class chart sends
a nonzero cocycle class to a nonzero homology element in the same degree.

Source: derived here. -/
theorem nativeHomology_ne_zero_of_zeroDifferentials (n : ℤ) (z : Cocycle K L n)
    (hz : z ≠ 0) : (homologyAddEquiv K L n).symm (CohomologyClass.mk z) ≠ 0 := by
  intro h
  have hc := congrArg (homologyAddEquiv K L n) h
  apply mk_ne_zero_of_zeroDifferentials hK hL n z hz
  simpa only [AddEquiv.apply_symm_apply, map_zero] using hc

end CochainComplex.HomComplex
