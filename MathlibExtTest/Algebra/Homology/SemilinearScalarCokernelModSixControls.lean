/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.SemilinearRegularTorModSixControls
public import MathlibExt.Algebra.Category.ModuleCat.SemilinearPrincipalTorCriteria

/-!
# Actual scalar-cokernel class and regular principal Tor transport controls

For the native restricted $\mathbb Z$-module $\mathbb Z/6$, the actual
quotient by scalar two has the nonzero original class of coefficient one.
The semilinear identity coefficient map sends it to the nonzero actual
target quotient class, since the original coefficient map is bijective.

At scalar five, source and target ring regularity have both been proved,
so the actual principal first-Tor comparison is bijective. These two
controls separate actual quotient transport from the regularity conditions
needed to apply the principal Tor-one computations.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CochainComplex.NegativeCyclic SemilinearScalar ModuleCat.RegularElement
open SemilinearRegularTorControls

namespace SemilinearRegularTorControls

/-- **Actual original source scalar-cokernel class of coefficient one.**

The source class is the native quotient representative of coefficient
one modulo the actual integer scalar-two image on the restricted module.

Source: derived here. -/
def sourceCokernelOne : SemilinearScalar.cokernel (M := sourceCoefficient) (2 : ℤ) :=
  SemilinearScalar.cokernelMk (2 : ℤ) (show sourceCoefficient from (1 : ZMod 6))

/-- **Nonzero actual original scalar-cokernel class.**

The actual class of one modulo the scalar-two image is nonzero because
no coefficient in $\mathbb Z/6$ satisfies $2n=1$. The finite ring
calculation concerns the original scalar action.

Source: derived here. -/
theorem sourceCokernelOne_ne_zero : sourceCokernelOne ≠ 0 := by
  intro h
  have hm : (show sourceCoefficient from (1 : ZMod 6)) ∈
      SemilinearScalar.range (M := sourceCoefficient) (2 : ℤ) :=
    (QuotientAddGroup.eq_zero_iff (show sourceCoefficient from (1 : ZMod 6))).1 h
  obtain ⟨n, hn⟩ := hm
  have hno : ¬ ∃ n : ZMod 6, (2 : ZMod 6) * n = 1 := by decide
  apply hno
  refine ⟨n, ?_⟩
  change semilinearModSixRingMap 2 • (show ZMod 6 from n) = (1 : ZMod 6) at hn
  simpa [semilinearModSixRingMap] using hn

/-- **Nonzero actual target image of the original quotient representative.**

The actual semilinear scalar-cokernel map sends the original class of one
to a nonzero target class. The proof uses concrete coefficient bijectivity
and the earned native quotient-map injectivity theorem.

Source: derived here. -/
theorem targetCokernelOne_ne_zero :
    SemilinearScalar.cokernelMap semilinearModSixRingMap 2 coefficient sourceCokernelOne ≠ 0 := by
  intro h
  apply sourceCokernelOne_ne_zero
  exact SemilinearScalar.cokernelMap_injective_of_bijective
    semilinearModSixRingMap 2 coefficient coefficient_bijective
    (h.trans (map_zero _).symm)

/-- **Actual bijective principal first-Tor transport at scalar five.**

The semilinear identity coefficient map is bijective, and the original
scalar-five source and target ring regularity proofs hold. Thus the
computed actual principal first-Tor map is bijective by its native
scalar-kernel criterion.

Source: derived here. -/
theorem scalarFiveTorMap_bijective : Function.Bijective scalarFiveTorMap :=
  semilinearPrincipalTorOneMap_bijective semilinearModSixRingMap sourceCoefficient
    targetCoefficient 5 five_leftRegular image_five_leftRegular coefficient coefficient_bijective

end SemilinearRegularTorControls
