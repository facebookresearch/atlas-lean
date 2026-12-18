/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductActionScalarKernelCokernelIsomorphisms

/-!
# Actual scalar restriction compares the original natural selected-defect boundary objects

The existing scalar kernel/cokernel isomorphisms and native equal-operator
isomorphisms compare the original selected defects. Inclusion and projection
squares retain all actual coefficient maps and both monoid actions.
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

/-- **Actual scalar restriction retains the natural target kernel object.**
Fix arbitrary rings \(R,S\), a ring homomorphism \(\phi:R\to S\),
monoids \(M,N\), central \(z\in M\), and original product actions over \(S\).
Write \(d_X=\rho_X(z,1)-1\) and \(H=H_\phi\) for actual native scalar restriction.

For \(\phi:R\to S\), central \(z\in M\), and original \(X\),
the earned native isomorphism is \(H_\phi(\ker d_X)\simeq\ker d_{H_\phi X}\).
It composes the existing exact scalar comparison with the proven original defect equality.

Source: derived here.
-/
def scalarNaturalKernelIso (φ : R →+* S) (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action CS P) : (scalarActionRestriction φ).obj (kernel (firstLoopActionDefect z hz X)) ≅
      kernel (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X)) :=
  scalarActionKernelIso φ z hz X ≪≫ kernelIsoOfEq (scalarActionRestriction_defect φ z hz X)

/-- **The actual natural scalar kernel comparison retains its original inclusion.**
Fix arbitrary rings \(R,S\), a ring homomorphism \(\phi:R\to S\),
monoids \(M,N\), central \(z\in M\), and original product actions over \(S\).
Write \(d_X=\rho_X(z,1)-1\) and \(H=H_\phi\) for actual native scalar restriction.

The exact native equation is \(\kappa_X\iota_{d_{HX}}=H(\iota_{d_X})\),
retaining the original selected-defect objects and action coefficient maps.

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem scalarNaturalKernelIso_ι (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    (scalarNaturalKernelIso φ z hz X).hom ≫
      kernel.ι (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X)) =
        (scalarActionRestriction φ).map (kernel.ι (firstLoopActionDefect z hz X)) := by
  simp only [scalarNaturalKernelIso, Iso.trans_hom, Category.assoc,
    kernelIsoOfEq_hom_comp_ι, scalarActionKernelIso_ι]

/-- **Actual scalar restriction retains the natural target quotient object.**
Fix arbitrary rings \(R,S\), a ring homomorphism \(\phi:R\to S\),
monoids \(M,N\), central \(z\in M\), and original product actions over \(S\).
Write \(d_X=\rho_X(z,1)-1\) and \(H=H_\phi\) for actual native scalar restriction.

The earned native isomorphism is
\(H_\phi(\mathrm{coker}\,d_X)\simeq\mathrm{coker}\,d_{H_\phi X}\),
with original native quotient maps and both monoid actions retained.

Source: derived here.
-/
def scalarNaturalCokernelIso (φ : R →+* S) (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action CS P) : (scalarActionRestriction φ).obj (cokernel (firstLoopActionDefect z hz X)) ≅
      cokernel (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X)) :=
  scalarActionCokernelIso φ z hz X ≪≫ cokernelIsoOfEq (scalarActionRestriction_defect φ z hz X)

/-- **The actual natural scalar quotient comparison retains its original projection.**
Fix arbitrary rings \(R,S\), a ring homomorphism \(\phi:R\to S\),
monoids \(M,N\), central \(z\in M\), and original product actions over \(S\).
Write \(d_X=\rho_X(z,1)-1\) and \(H=H_\phi\) for actual native scalar restriction.

The exact native equation is \(H(\pi_{d_X})\chi_X=\pi_{d_{HX}}\),
on the original native source and target quotient objects.

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem scalarNaturalCokernelIso_π (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    (scalarActionRestriction φ).map (cokernel.π (firstLoopActionDefect z hz X)) ≫
      (scalarNaturalCokernelIso φ z hz X).hom =
        cokernel.π (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X)) := by
  simp only [scalarNaturalCokernelIso, Iso.trans_hom, ← Category.assoc,
    scalarActionCokernelIso_π, π_comp_cokernelIsoOfEq_hom]

/-- **The actual inverse quotient comparison retains its original projection.**
Fix arbitrary rings \(R,S\), a ring homomorphism \(\phi:R\to S\),
monoids \(M,N\), central \(z\in M\), and original product actions over \(S\).
Write \(d_X=\rho_X(z,1)-1\) and \(H=H_\phi\) for actual native scalar restriction.

The same native maps satisfy \(\pi_{d_{HX}}\chi_X^{-1}=H(\pi_{d_X})\).
This equation retains the original scalar coefficient and native quotient representative map.

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem scalarNaturalCokernelIso_π_inv (φ : R →+* S) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action CS P) :
    cokernel.π (firstLoopActionDefect z hz ((scalarActionRestriction φ).obj X)) ≫
      (scalarNaturalCokernelIso φ z hz X).inv =
        (scalarActionRestriction φ).map (cokernel.π (firstLoopActionDefect z hz X)) := by
  have h := congrArg (fun f => f ≫ (scalarNaturalCokernelIso φ z hz X).inv)
    (scalarNaturalCokernelIso_π φ z hz X)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h.symm

end MathlibExt.ScalarBoundaryObservation
