/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ActionCentralLoopNativeDiagram

/-!
# Native action restriction retains actual loop defects and their parameter kernels

Restriction along an actual monoid map keeps the original module
coefficients. Native pointwise precomposition gives the kernel/cokernel
restriction isomorphisms, without a kernel-preservation hypothesis on a coefficient functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uP vC

namespace MathlibExt.ActionCentralLoop

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {M : Type uM} [Monoid M] {N : Type uN} [Monoid N] {P : Type uP} [Monoid P]

local notation "C" => ModuleCat.{vC} R

/-- **Native action restriction carries the actual selected-loop defect family.**
Let \(R\) be a ring, \(M,N,P\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier world.
The actual monoid maps are \(f:M\to N\) and, where used, \(g:N\to P\).

For a ring \(R\), monoid map \(f:M\to N\), and \(z\in M\), restricting
an \(N\)-action retains its original module and gives
\(\operatorname{res}_f^*(D_z)=D_{f(z)}\). No centrality or surjectivity condition is needed.

Source: derived here.
-/
theorem selectedLoopDefect_restriction (f : M →* N) (z : M) :
    whiskerLeft (Action.res C f) (selectedLoopDefectFamily z) =
      selectedLoopDefectFamily (f z) := rfl

/-- **The actual restricted coefficient keeps its original carrier morphism.**
Let \(R\) be a ring, \(M,N,P\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier world.
The actual monoid maps are \(f:M\to N\) and, where used, \(g:N\to P\).

For a native \(N\)-coefficient \(p:X\to Y\), the restriction functor maps it
to a coefficient with exactly the original \(p.\mathrm{hom}\), on the same modules.

Source: derived here.
-/
theorem actionRestriction_coefficient_hom (f : M →* N)
    {X Y : Action C N} (p : X ⟶ Y) : ((Action.res C f).map p).hom = p.hom := rfl

/-- **Composed native restrictions keep the original selected-loop value.**
Let \(R\) be a ring, \(M,N,P\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier world.
The actual monoid maps are \(f:M\to N\) and, where used, \(g:N\to P\).

For \(f:M\to N\), \(g:N\to P\), and an actual \(P\)-action \(X\), the
twice restricted module defect is exactly \(\rho_X(g(f(z)))-1\).

Source: derived here.
-/
theorem selectedLoopDefect_restriction_comp (f : M →* N) (g : N →* P)
    (z : M) (X : Action C P) :
    (selectedLoopDefectFamily z).app ((Action.res C f).obj ((Action.res C g).obj X)) =
      (selectedLoopDefectFamily (g (f z))).app X := rfl

/-- **A central loop retains its actual operator on the restricted action diagram.**
Let \(R\) be a ring, \(M,N,P\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier world.
The actual monoid maps are \(f:M\to N\) and, where used, \(g:N\to P\).

For central \(z\in M\) and an arbitrary \(N\)-action \(X\), the restricted
SingleObj diagram defect has component \(\rho_X(f(z))-1\). No claim that \(f(z)\)
is central in all of \(N\) is required or made.

Source: derived here.
-/
theorem centralLoopDiagramDefect_restriction_app (f : M →* N) (z : M)
    (hz : ∀ m : M, z * m = m * z) (X : Action C N) (i : SingleObj M) :
    (centralLoopDiagramDefect z hz ((Action.res C f).obj X)).app i =
      (selectedLoopDefectFamily (f z)).app X := rfl

/-- **The actual native parameter kernel commutes with monoid-action restriction.**
Let \(R\) be a ring, \(M,N,P\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier world.
The actual monoid maps are \(f:M\to N\) and, where used, \(g:N\to P\).

For \(f:M\to N\) and \(z\in M\), native pointwise precomposition gives
\(\operatorname{res}_f\mathbin{\circ}\ker D_z\simeq\ker D_{f(z)}\), with the
original coefficient maps. The isomorphism is earned from precomposition, not assumed.

Source: derived here.
-/
def selectedLoopKernelRestrictionIso (f : M →* N) (z : M) :
    Action.res C f ⋙ kernel (selectedLoopDefectFamily z) ≅
      kernel (selectedLoopDefectFamily (f z)) :=
  PreservesKernel.iso ((whiskeringLeft (Action C N) (Action C M) C).obj (Action.res C f))
    (selectedLoopDefectFamily z)

/-- **The native parameter cokernel also commutes with actual action restriction.**
Let \(R\) be a ring, \(M,N,P\) monoids, and \(C=\mathrm{Mod}_R\) in an independent carrier world.
The actual monoid maps are \(f:M\to N\) and, where used, \(g:N\to P\).

For the same \(R,M,N,f,z\), native pointwise precomposition gives
\(\operatorname{res}_f\mathbin{\circ}\operatorname{coker}D_z\simeq
\operatorname{coker}D_{f(z)}\), retaining the actual original quotient coefficients.

Source: derived here.
-/
def selectedLoopCokernelRestrictionIso (f : M →* N) (z : M) :
    Action.res C f ⋙ cokernel (selectedLoopDefectFamily z) ≅
      cokernel (selectedLoopDefectFamily (f z)) :=
  PreservesCokernel.iso ((whiskeringLeft (Action C N) (Action C M) C).obj (Action.res C f))
    (selectedLoopDefectFamily z)

end MathlibExt.ActionCentralLoop
