/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ScalarSemilinearBoundaryCoefficients
public import MathlibExtTest.Algebra.Homology.NonflatScalarBoundaryInvisibleUnit

/-!
# The nonzero nonmonic semilinear two-action coefficient retains its zero boundary maps

The original restricted matrix coefficient is genuinely phi-semilinear
on its original module carriers. Its kernel and quotient maps vanish,
while the actual coefficient is nonzero/nonmonic on a nonflat integral module.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatSemilinearBoundary

open CategoryTheory CategoryTheory.Limits MathlibExt.ScalarBoundaryObservation
open MathlibExt.BoundaryObservation MathlibExt.ProductActionScalar
open MathlibExtTest.RegularMatrixTwoAction MathlibExtTest.NonflatScalarInvisible

local notation "g" => (Multiplicative.ofAdd 1 : Multiplicative ℕ)
local notation "V" => (H.obj X).V

/-- **The original restricted coefficient is an actual semilinear action morphism.**
Use the original \(M_2(\mathbb Z/4)\) two-action module \(X\), integer
restriction \(H\) along \(\phi\), and coefficient \(2E_{12}\). Original
carriers, scalar actions, monoid loops and nonflat tensor controls are retained.

Let \(f=H(2E_{12}):(HX)_R\to H(X_S)\), retaining the original two actions.
Its underlying map is the actual original matrix coefficient on the restricted integral carrier.

Source: derived here.
-/
def semilinearCoefficient : H.obj X ⟶ H.obj X := H.map coefficient

/-- **The actual coefficient satisfies its original phi-semilinear scalar equation.**
Use the original \(M_2(\mathbb Z/4)\) two-action module \(X\), integer
restriction \(H\) along \(\phi\), and coefficient \(2E_{12}\). Original
carriers, scalar actions, monoid loops and nonflat tensor controls are retained.

For original \(r\in\mathbb Z\), \(q\in(HX).V\), one has
\(f(rq)=\phi(r)f(q)\) on the original S-module target carrier.
No scalar-Functor.Linear or central-image assumption is introduced.

Source: derived here.
-/
theorem semilinearCoefficient_smul (r : ℤ) (q : V) :
    (show X.V from semilinearCoefficient.hom (r • q)) =
      φ r • (show X.V from semilinearCoefficient.hom q) :=
  scalarSemilinearCoefficient_smul φ semilinearCoefficient r q

/-- **The actual original semilinear coefficient is nonzero and nonmonic.**
Use the original \(M_2(\mathbb Z/4)\) two-action module \(X\), integer
restriction \(H\) along \(\phi\), and coefficient \(2E_{12}\). Original
carriers, scalar actions, monoid loops and nonflat tensor controls are retained.

The published original restricted coefficient retains these two properties
on the actual integral two-action module, even though its native boundary maps vanish.

Source: derived here.
-/
theorem semilinearCoefficient_nonzero_nonmono :
    semilinearCoefficient ≠ 0 ∧ ¬ Mono semilinearCoefficient :=
  ⟨restricted_coefficient_nonzero, restricted_coefficient_not_mono⟩

/-- **The original scalar-compared semilinear kernel map is zero.**
Use the original \(M_2(\mathbb Z/4)\) two-action module \(X\), integer
restriction \(H\) along \(\phi\), and coefficient \(2E_{12}\). Original
carriers, scalar actions, monoid loops and nonflat tensor controls are retained.

The actual original native kernel coefficient of \(f\) vanishes; composing
with the earned inverse scalar kernel isomorphism keeps the semilinear kernel map zero.

Source: derived here.
-/
theorem semilinearCoefficient_kernel_zero :
    scalarSemilinearKernelMap φ g (fun m => mul_comm _ _) semilinearCoefficient = 0 := by
  have hd := scalarActionRestriction_defect φ g (fun m => mul_comm _ _) X
  have hk := restricted_boundary_zero.1
  have hk' : kernel.map (firstLoopActionDefect g (fun m => mul_comm _ _) (H.obj X))
      (firstLoopActionDefect g (fun m => mul_comm _ _) (H.obj X))
      semilinearCoefficient semilinearCoefficient
      (firstLoopActionDefect_coefficient_square g (fun m => mul_comm _ _)
        semilinearCoefficient) = 0 := by
    simpa only [hd] using hk
  change kernel.map (firstLoopActionDefect g (fun m => mul_comm _ _) (H.obj X))
      (firstLoopActionDefect g (fun m => mul_comm _ _) (H.obj X))
      semilinearCoefficient semilinearCoefficient
      (firstLoopActionDefect_coefficient_square g (fun m => mul_comm _ _)
        semilinearCoefficient) ≫ (scalarNaturalKernelIso φ g (fun m => mul_comm _ _) X).inv = 0
  rw [hk', zero_comp]

/-- **The original scalar-compared semilinear quotient map is zero.**
Use the original \(M_2(\mathbb Z/4)\) two-action module \(X\), integer
restriction \(H\) along \(\phi\), and coefficient \(2E_{12}\). Original
carriers, scalar actions, monoid loops and nonflat tensor controls are retained.

The actual original quotient coefficient also vanishes; composing with
the earned inverse scalar quotient isomorphism retains the zero semilinear quotient map.

Source: derived here.
-/
theorem semilinearCoefficient_cokernel_zero :
    scalarSemilinearCokernelMap φ g (fun m => mul_comm _ _) semilinearCoefficient = 0 := by
  have hd := scalarActionRestriction_defect φ g (fun m => mul_comm _ _) X
  have hq := restricted_boundary_zero.2
  have hq' : cokernel.map (firstLoopActionDefect g (fun m => mul_comm _ _) (H.obj X))
      (firstLoopActionDefect g (fun m => mul_comm _ _) (H.obj X))
      semilinearCoefficient semilinearCoefficient
      (firstLoopActionDefect_coefficient_square g (fun m => mul_comm _ _)
        semilinearCoefficient) = 0 := by
    simpa only [hd] using hq
  change cokernel.map (firstLoopActionDefect g (fun m => mul_comm _ _) (H.obj X))
      (firstLoopActionDefect g (fun m => mul_comm _ _) (H.obj X))
      semilinearCoefficient semilinearCoefficient
      (firstLoopActionDefect_coefficient_square g (fun m => mul_comm _ _)
        semilinearCoefficient) ≫ (scalarNaturalCokernelIso φ g (fun m => mul_comm _ _) X).inv = 0
  rw [hq', zero_comp]

/-- **The genuine original nonflat control retains the semilinear boundary behaviour.**
Use the original \(M_2(\mathbb Z/4)\) two-action module \(X\), integer
restriction \(H\) along \(\phi\), and coefficient \(2E_{12}\). Original
carriers, scalar actions, monoid loops and nonflat tensor controls are retained.

The original semilinear coefficient is nonzero/nonmonic and has two zero
native scalar-compared boundary maps. The same integral module retains actual tensor
monicity failure for the original injective integer-four map.

Source: derived here.
-/
theorem original_nonflat_semilinear_boundary_control :
    semilinearCoefficient ≠ 0 ∧ ¬ Mono semilinearCoefficient ∧
      scalarSemilinearKernelMap φ g (fun m => mul_comm _ _) semilinearCoefficient = 0 ∧
      scalarSemilinearCokernelMap φ g (fun m => mul_comm _ _) semilinearCoefficient = 0 ∧
      ¬ Function.Injective (((4 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor V) :=
  ⟨semilinearCoefficient_nonzero_nonmono.1, semilinearCoefficient_nonzero_nonmono.2,
    semilinearCoefficient_kernel_zero, semilinearCoefficient_cokernel_zero,
    integer_four_tensor_not_injective⟩

end MathlibExtTest.NonflatSemilinearBoundary
