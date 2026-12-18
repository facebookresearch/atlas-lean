/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ScalarNaturalBoundaryEndpointIsomorphisms

/-!
# Actual natural scalar boundary comparisons retain every original coefficient square

Original native inclusion and projection equations prove the scalar
kernel and cokernel coefficient squares. They retain the actual
selected-defect maps and both original product-action structures.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS uM uN vV

namespace MathlibExt.ScalarBoundaryObservation

open CategoryTheory CategoryTheory.Limits MathlibExt.ProductActionScalar

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]
variable {M : Type uM} [Monoid M] {N : Type uN} [Monoid N]

local notation "CS" => ModuleCat.{vV} S
local notation "P" => M × N

/-- **The actual scalar kernel comparison retains original coefficient naturality.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\),
central \(z\in M\), and original product actions \(X,Y\) over \(S\).
Write \(d_X=\rho_X(z,1)-1\) and \(H=H_\phi\); all native boundary maps are original.

For original \(f:X\to Y\), the native maps satisfy
\(\kappa_XK_R(Hf)=H(K_S(f))\kappa_Y\), using actual selected-defect
kernels over both rings and the original product-action coefficient.

Source: derived here.
-/
theorem scalarNaturalKernelIso_naturality (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) {X Y : Action CS P} (f : X ⟶ Y) :
    (scalarNaturalKernelIso φ z hz X).hom ≫
      kernel.map (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X))
        (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj Y))
        ((scalarActionRestriction φ).map f) ((scalarActionRestriction φ).map f)
        (firstLoopActionDefect_coefficient_square z hz ((scalarActionRestriction φ).map f)) =
      (scalarActionRestriction φ).map (kernel.map (firstLoopActionDefect z hz X)
        (firstLoopActionDefect z hz Y) f f (firstLoopActionDefect_coefficient_square z hz f)) ≫
          (scalarNaturalKernelIso φ z hz Y).hom := by
  apply (cancel_mono
    (kernel.ι (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj Y)))).mp
  simp [kernel.map, Category.assoc, scalarNaturalKernelIso_ι,
    scalarNaturalKernelIso_ι_assoc, ← Functor.map_comp]

/-- **The actual scalar quotient comparison retains original coefficient naturality.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\),
central \(z\in M\), and original product actions \(X,Y\) over \(S\).
Write \(d_X=\rho_X(z,1)-1\) and \(H=H_\phi\); all native boundary maps are original.

For the same original \(f\), the native maps satisfy
\(\chi_XQ_R(Hf)=H(Q_S(f))\chi_Y\), using actual scalar restriction
and the original native quotient projections.

Source: derived here.
-/
theorem scalarNaturalCokernelIso_naturality (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) {X Y : Action CS P} (f : X ⟶ Y) :
    (scalarNaturalCokernelIso φ z hz X).hom ≫
      cokernel.map (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X))
        (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj Y))
        ((scalarActionRestriction φ).map f) ((scalarActionRestriction φ).map f)
        (firstLoopActionDefect_coefficient_square z hz ((scalarActionRestriction φ).map f)) =
      (scalarActionRestriction φ).map (cokernel.map (firstLoopActionDefect z hz X)
        (firstLoopActionDefect z hz Y) f f (firstLoopActionDefect_coefficient_square z hz f)) ≫
          (scalarNaturalCokernelIso φ z hz Y).hom := by
  apply (cancel_epi
    (cokernel.π (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X)) ≫
      (scalarNaturalCokernelIso φ z hz X).inv)).mp
  have left :
      (cokernel.π (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X)) ≫
        (scalarNaturalCokernelIso φ z hz X).inv) ≫
        ((scalarNaturalCokernelIso φ z hz X).hom ≫
          cokernel.map (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X))
            (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj Y))
            ((scalarActionRestriction φ).map f) ((scalarActionRestriction φ).map f)
            (firstLoopActionDefect_coefficient_square z hz
              ((scalarActionRestriction φ).map f))) =
        (scalarActionRestriction φ).map f ≫
          cokernel.π (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj Y)) := by
    simp [Category.assoc, cokernel.map]
  rw [left]
  symm
  calc
    (cokernel.π (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X)) ≫
        (scalarNaturalCokernelIso φ z hz X).inv) ≫
        ((scalarActionRestriction φ).map (cokernel.map (firstLoopActionDefect z hz X)
          (firstLoopActionDefect z hz Y) f f (firstLoopActionDefect_coefficient_square z hz f)) ≫
            (scalarNaturalCokernelIso φ z hz Y).hom) =
        (scalarActionRestriction φ).map (cokernel.π (firstLoopActionDefect z hz X)) ≫
          (scalarActionRestriction φ).map (cokernel.map (firstLoopActionDefect z hz X)
            (firstLoopActionDefect z hz Y) f f
            (firstLoopActionDefect_coefficient_square z hz f)) ≫
              (scalarNaturalCokernelIso φ z hz Y).hom := by
      simp only [Category.assoc, scalarNaturalCokernelIso_π_inv_assoc]
    _ = (scalarActionRestriction φ).map (f ≫ cokernel.π (firstLoopActionDefect z hz Y)) ≫
          (scalarNaturalCokernelIso φ z hz Y).hom := by
      rw [← Category.assoc, ← Functor.map_comp]
      simp [cokernel.map]
    _ = (scalarActionRestriction φ).map f ≫
          cokernel.π (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj Y)) := by
      rw [Functor.map_comp, Category.assoc, scalarNaturalCokernelIso_π]

end MathlibExt.ScalarBoundaryObservation
