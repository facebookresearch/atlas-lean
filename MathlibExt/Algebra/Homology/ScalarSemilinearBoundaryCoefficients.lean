/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ScalarBoundaryEndRingTransport

/-!
# Actual semilinear product-action coefficients retain original boundary maps and endomorphism order

An actual R-linear action map into scalar restriction is genuinely
phi-semilinear on the original module carriers. The canonical scalar
boundary isomorphisms transport its original kernel/cokernel maps,
with coefficient-endomorphism intertwining retained in the native order.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS uM uN vV

namespace MathlibExt.ScalarBoundaryObservation

open CategoryTheory CategoryTheory.Limits MathlibExt.ProductActionScalar
open MathlibExt.BoundaryObservation

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S]
variable {M : Type uM} [Monoid M] {N : Type uN} [Monoid N]

local notation "CR" => ModuleCat.{vV} R
local notation "CS" => ModuleCat.{vV} S
local notation "P" => M × N

/-- **An actual restriction-target action coefficient is phi-semilinear on original carriers.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
an original action \(Y\) over \(R\), and original action \(X\) over \(S\).
The actual coefficient \(f:Y\to H_\phi(X)\) retains both monoid actions and original carriers.

For \(f:Y_R\to H_\phi(X_S)\), native R-linearity gives
\(f(ry)=\phi(r)f(y)\), with the original S-module target carrier retained.
Both monoid-action intertwining laws are already part of the actual coefficient.

Source: derived here.
-/
theorem scalarSemilinearCoefficient_smul (φ : R →+* S)
    {Y : Action CR P} {X : Action CS P} (f : Y ⟶ (scalarActionRestriction φ).obj X)
    (r : R) (y : Y.V) :
    (show X.V from f.hom (r • y)) = φ r • (show X.V from f.hom y) := by
  rw [map_smul]
  exact scalarActionRestriction_smul φ X r (f.hom y)

/-- **The actual semilinear coefficient has its original scalar-compared kernel map.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
an original action \(Y\) over \(R\), and original action \(X\) over \(S\).
The actual coefficient \(f:Y\to H_\phi(X)\) retains both monoid actions and original carriers.

For \(f:Y_R\to H(X_S)\), its native map is
\(K_R(f)\kappa_X^{-1}:K_R(Y)\to H(K_S(X))\), with original selected-defect kernels retained.

Source: derived here.
-/
def scalarSemilinearKernelMap (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) {Y : Action CR P} {X : Action CS P}
    (f : Y ⟶ (scalarActionRestriction φ).obj X) :
    kernel (firstLoopActionDefect z hz Y) ⟶
      (scalarActionRestriction φ).obj (kernel (firstLoopActionDefect z hz X)) :=
  kernel.map (firstLoopActionDefect z hz Y)
    (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X)) f f
    (firstLoopActionDefect_coefficient_square z hz f) ≫
      (scalarNaturalKernelIso φ z hz X).inv

/-- **The actual semilinear coefficient has its original scalar-compared quotient map.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
an original action \(Y\) over \(R\), and original action \(X\) over \(S\).
The actual coefficient \(f:Y\to H_\phi(X)\) retains both monoid actions and original carriers.

The corresponding native map is
\(Q_R(f)\chi_X^{-1}:Q_R(Y)\to H(Q_S(X))\), retaining the original action coefficient and quotients.

Source: derived here.
-/
def scalarSemilinearCokernelMap (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) {Y : Action CR P} {X : Action CS P}
    (f : Y ⟶ (scalarActionRestriction φ).obj X) :
    cokernel (firstLoopActionDefect z hz Y) ⟶
      (scalarActionRestriction φ).obj (cokernel (firstLoopActionDefect z hz X)) :=
  cokernel.map (firstLoopActionDefect z hz Y)
    (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X)) f f
    (firstLoopActionDefect_coefficient_square z hz f) ≫
      (scalarNaturalCokernelIso φ z hz X).inv

/-- **Original endomorphism intertwining is retained by the actual semilinear kernel coefficient.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
an original action \(Y\) over \(R\), and original action \(X\) over \(S\).
The actual coefficient \(f:Y\to H_\phi(X)\) retains both monoid actions and original carriers.

For original \(a\in\mathrm{End}(Y_R)\), \(b\in\mathrm{End}(X_S)\), and
\(af=fH(b)\), the actual map satisfies
\(K_R(a)K_\phi(f)=K_\phi(f)H(K_S(b))\), with the original native composition order.

Source: derived here.
-/
theorem scalarSemilinearKernelMap_intertwines (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) {Y : Action CR P} {X : Action CS P}
    (f : Y ⟶ (scalarActionRestriction φ).obj X) (a : End Y) (b : End X)
    (h : a.asHom ≫ f = f ≫ (scalarActionRestriction φ).map b.asHom) :
    (kernelBoundaryEnd (firstLoopActionDefectFamily z hz) Y a).asHom ≫
        scalarSemilinearKernelMap φ z hz f =
      scalarSemilinearKernelMap φ z hz f ≫ (scalarActionRestriction φ).map
        (kernelBoundaryEnd (firstLoopActionDefectFamily z hz) X b).asHom := by
  let k := kernel.map (firstLoopActionDefect z hz Y)
    (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X)) f f
    (firstLoopActionDefect_coefficient_square z hz f)
  let bh : End ((scalarActionRestriction φ).obj X) :=
    additiveFunctorEndRingMap (scalarActionRestriction φ) X b
  have hk : (kernelBoundaryEnd (firstLoopActionDefectFamily z hz) Y a).asHom ≫ k =
      k ≫ (kernelBoundaryEnd (firstLoopActionDefectFamily z hz)
        ((scalarActionRestriction φ).obj X) bh).asHom := by
    apply (cancel_mono
      (kernel.ι (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X)))).mp
    simp [k, bh, kernelBoundaryEnd, kernel.map, Category.assoc, h]
  have hb : (scalarNaturalKernelIso φ z hz X).inv ≫ (scalarActionRestriction φ).map
      (kernelBoundaryEnd (firstLoopActionDefectFamily z hz) X b).asHom =
      (kernelBoundaryEnd (firstLoopActionDefectFamily z hz)
        ((scalarActionRestriction φ).obj X) bh).asHom ≫
          (scalarNaturalKernelIso φ z hz X).inv := by
    apply (cancel_mono (scalarNaturalKernelIso φ z hz X).hom).mp
    have hn := congrArg (fun q => (scalarNaturalKernelIso φ z hz X).inv ≫ q)
      (scalarNaturalKernelIso_naturality φ z hz b.asHom)
    simpa [bh, kernelBoundaryEnd, Category.assoc] using hn.symm
  change (kernelBoundaryEnd (firstLoopActionDefectFamily z hz) Y a).asHom ≫
    (k ≫ (scalarNaturalKernelIso φ z hz X).inv) = _
  rw [← Category.assoc, hk, Category.assoc, ← hb, ← Category.assoc]

/-- **The semilinear quotient coefficient retains original endomorphism intertwining.**
Fix arbitrary rings \(R,S\), \(\phi:R\to S\), monoids \(M,N\), central \(z\),
an original action \(Y\) over \(R\), and original action \(X\) over \(S\).
The actual coefficient \(f:Y\to H_\phi(X)\) retains both monoid actions and original carriers.

With the same actual \(af=fH(b)\), the native equation is
\(Q_R(a)Q_\phi(f)=Q_\phi(f)H(Q_S(b))\), retaining original quotients and coefficient order.

Source: derived here.
-/
theorem scalarSemilinearCokernelMap_intertwines (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) {Y : Action CR P} {X : Action CS P}
    (f : Y ⟶ (scalarActionRestriction φ).obj X) (a : End Y) (b : End X)
    (h : a.asHom ≫ f = f ≫ (scalarActionRestriction φ).map b.asHom) :
    (cokernelBoundaryEnd (firstLoopActionDefectFamily z hz) Y a).asHom ≫
        scalarSemilinearCokernelMap φ z hz f =
      scalarSemilinearCokernelMap φ z hz f ≫ (scalarActionRestriction φ).map
        (cokernelBoundaryEnd (firstLoopActionDefectFamily z hz) X b).asHom := by
  let q := cokernel.map (firstLoopActionDefect z hz Y)
    (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X)) f f
    (firstLoopActionDefect_coefficient_square z hz f)
  let bh : End ((scalarActionRestriction φ).obj X) :=
    additiveFunctorEndRingMap (scalarActionRestriction φ) X b
  have hq : (cokernelBoundaryEnd (firstLoopActionDefectFamily z hz) Y a).asHom ≫ q =
      q ≫ (cokernelBoundaryEnd (firstLoopActionDefectFamily z hz)
        ((scalarActionRestriction φ).obj X) bh).asHom := by
    apply (cancel_epi (cokernel.π (firstLoopActionDefect z hz Y))).mp
    have hs := congrArg (fun p => p ≫
      cokernel.π (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X))) h
    simpa [q, bh, cokernelBoundaryEnd, cokernel.map, Category.assoc] using hs
  have hb : (scalarNaturalCokernelIso φ z hz X).inv ≫ (scalarActionRestriction φ).map
      (cokernelBoundaryEnd (firstLoopActionDefectFamily z hz) X b).asHom =
      (cokernelBoundaryEnd (firstLoopActionDefectFamily z hz)
        ((scalarActionRestriction φ).obj X) bh).asHom ≫
          (scalarNaturalCokernelIso φ z hz X).inv := by
    apply (cancel_mono (scalarNaturalCokernelIso φ z hz X).hom).mp
    have hn := congrArg (fun p => (scalarNaturalCokernelIso φ z hz X).inv ≫ p)
      (scalarNaturalCokernelIso_naturality φ z hz b.asHom)
    simpa [bh, cokernelBoundaryEnd, Category.assoc] using hn.symm
  change (cokernelBoundaryEnd (firstLoopActionDefectFamily z hz) Y a).asHom ≫
    (q ≫ (scalarNaturalCokernelIso φ z hz X).inv) = _
  rw [← Category.assoc, hq, Category.assoc, ← hb, ← Category.assoc]

end MathlibExt.ScalarBoundaryObservation
