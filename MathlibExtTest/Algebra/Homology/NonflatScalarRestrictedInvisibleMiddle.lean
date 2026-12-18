/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.NoncommMatrixInvisibleMiddle
public import MathlibExtTest.Algebra.Homology.RegularMatrixTwoActionScalarRestriction
public import MathlibExtTest.Algebra.Homology.RegularMatrixNonflatIntegerTensor

/-!
# Actual nonflat scalar restriction retains invisible coefficients and their faithful middle factor

The published exact scalar restriction keeps the original coefficient
nonzero/nonmonic. Its actual kernel and quotient maps vanish, whereas
the native middle factor remains detected on the original nonflat integral module.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatScalarInvisible

open CategoryTheory CategoryTheory.Limits MathlibExt.BoundaryInvisible
open MathlibExt.ProductActionScalar MathlibExtTest.RegularMatrixTwoAction
open MathlibExtTest.NoncommMatrixInvisible

local notation "g" => (Multiplicative.ofAdd 1 : Multiplicative ℕ)
local notation "d" => firstLoopActionDefect (R := S) g (fun m => mul_comm _ _) X
local notation "V" => (H.obj X).V

/-- **Actual scalar restriction preserves the original coefficient-addition law.**
Use the published native restriction \(H\) along \(\mathbb Z\to M_2(\mathbb Z/4)\)
and its original integral product-action module \(H(X)\). All maps,
nonzero/nonmonic controls and the original nonflat tensor unit are retained.

The published additive native \(H\) maps the actual equation \(f=d+d\)
to \(H(f)=H(d)+H(d)\), with original integral carrier and both action loops unchanged.

Source: derived here.
-/
theorem restricted_coefficient_sum : H.map coefficient = H.map d + H.map d := by
  rw [coefficient_eq_twice_defect, two_nsmul, H.map_add]

/-- **The original restricted coefficient retains its actual intertwining law.**
Use the published native restriction \(H\) along \(\mathbb Z\to M_2(\mathbb Z/4)\)
and its original integral product-action module \(H(X)\). All maps,
nonzero/nonmonic controls and the original nonflat tensor unit are retained.

The native equation is \(H(d)H(f)=H(f)H(d)\), by the published
original central-defect square and the actual functor map-composition law.

Source: derived here.
-/
theorem restricted_coefficient_square : H.map d ≫ H.map coefficient =
    H.map coefficient ≫ H.map d := by
  have hs := congrArg H.map
    (firstLoopActionDefect_coefficient_square g (fun m => mul_comm _ _) coefficient)
  simpa only [Functor.map_comp] using hs

/-- **The actual scalar-restricted coefficient is invisible on original integral boundaries.**
Use the published native restriction \(H\) along \(\mathbb Z\to M_2(\mathbb Z/4)\)
and its original integral product-action module \(H(X)\). All maps,
nonzero/nonmonic controls and the original nonflat tensor unit are retained.

The actual sum equation gives \(\iota_{\ker H(d)}H(f)=0\) and
\(H(f)\pi_{\mathrm{coker}\,H(d)}=0\), on the original restricted action objects.
No kernel- or quotient-zero desired-result premise is assumed.

Source: derived here.
-/
def restrictedInvisibleCoefficient : invisibleCoefficients (H.map d) (H.map d) :=
  ⟨H.map coefficient, by
    refine ⟨restricted_coefficient_square, ?_, ?_⟩
    · rw [restricted_coefficient_sum, Preadditive.comp_add, kernel.condition, zero_add]
    · rw [restricted_coefficient_sum, Preadditive.add_comp, cokernel.condition, zero_add]⟩

/-- **The original integral kernel and quotient coefficient maps both vanish.**
Use the published native restriction \(H\) along \(\mathbb Z\to M_2(\mathbb Z/4)\)
and its original integral product-action module \(H(X)\). All maps,
nonzero/nonmonic controls and the original nonflat tensor unit are retained.

The actual \(K(H(f)),Q(H(f))\) are zero, using the retained original
intertwining and native integral boundary objects.

Source: derived here.
-/
theorem restricted_boundary_zero :
    kernel.map (H.map d) (H.map d) (H.map coefficient) (H.map coefficient)
      restricted_coefficient_square = 0 ∧
    cokernel.map (H.map d) (H.map d) (H.map coefficient) (H.map coefficient)
      restricted_coefficient_square = 0 :=
  (mem_invisibleCoefficients_iff _ _ _ restricted_coefficient_square).mp
    restrictedInvisibleCoefficient.property

/-- **The actual restricted middle coefficient is still nonzero.**
Use the published native restriction \(H\) along \(\mathbb Z\to M_2(\mathbb Z/4)\)
and its original integral product-action module \(H(X)\). All maps,
nonzero/nonmonic controls and the original nonflat tensor unit are retained.

The original factorization recovers the published \(H(f)\ne0\),
so its native \(\Phi(H(f))\) is nonzero even though both original boundary maps vanish.

Source: derived here.
-/
theorem restricted_middle_nonzero :
    invisibleMiddleAddMonoidHom (H.map d) (H.map d) restrictedInvisibleCoefficient ≠ 0 := by
  intro h
  have hf := invisibleMiddleAddMonoidHom_fac _ _ restrictedInvisibleCoefficient
  rw [h, comp_zero, zero_comp] at hf
  exact restricted_coefficient_nonzero hf.symm

/-- **The original restricted coefficient is nonmonic beside its detected middle factor.**
Use the published native restriction \(H\) along \(\mathbb Z\to M_2(\mathbb Z/4)\)
and its original integral product-action module \(H(X)\). All maps,
nonzero/nonmonic controls and the original nonflat tensor unit are retained.

The published actual \(H(f)\) is nonzero and nonmonic, while its native
middle coefficient is nonzero. Original scalar restriction and coefficient values are retained.

Source: derived here.
-/
theorem original_restricted_nonmonic_control :
    H.map coefficient ≠ 0 ∧ ¬ Mono (H.map coefficient) ∧
      invisibleMiddleAddMonoidHom (H.map d) (H.map d) restrictedInvisibleCoefficient ≠ 0 :=
  ⟨restricted_coefficient_nonzero, restricted_coefficient_not_mono, restricted_middle_nonzero⟩

/-- **The actual faithful middle probe coexists with a genuine original tensor obstruction.**
Use the published native restriction \(H\) along \(\mathbb Z\to M_2(\mathbb Z/4)\)
and its original integral product-action module \(H(X)\). All maps,
nonzero/nonmonic controls and the original nonflat tensor unit are retained.

On this original integral module, integer multiplication by four is injective,
but its native tensor map is not: the published nonzero original unit tensor is killed.
The actual invisible coefficient still has a nonzero native middle factor.

Source: derived here.
-/
theorem actual_nonflat_invisible_middle_control :
    Function.Injective ((4 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ∧
      ¬ Function.Injective (((4 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor V) ∧
      invisibleMiddleAddMonoidHom (H.map d) (H.map d) restrictedInvisibleCoefficient ≠ 0 :=
  ⟨integer_four_injective, integer_four_tensor_not_injective, restricted_middle_nonzero⟩

end MathlibExtTest.NonflatScalarInvisible
