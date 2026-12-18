/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeInvisibleCoefficientClassification
public import MathlibExt.Algebra.Homology.ProductActionCentralDefect

/-!
# Original product-action invisible coefficients retain both actions in their middle factor

The native classification applies to the actual product-action
category. It retains the original selected defect, coefficient,
native coimage/image objects and both monoid actions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN vV

namespace MathlibExt.BoundaryInvisible

open CategoryTheory CategoryTheory.Limits MathlibExt.ProductActionScalar

variable {R : Type uR} [Ring R]
variable {M : Type uM} [Monoid M] {N : Type uN} [Monoid N]

local notation "C" => ModuleCat.{vV} R
local notation "P" => M × N

/-- **An original native boundary-invisible action coefficient enters its actual subgroup.**
Fix an arbitrary ring \(R\), monoids \(M,N\), and central \(z\in M\).
Objects \(X,Y\) belong to the original product-action category
\(\mathrm{Action}(\mathrm{ModuleCat}\,R)(M\times N)\), with original module carriers.

For \(f:X\to Y\), let \(d_X=\rho_X(z,1)-1\), \(d_Y=\rho_Y(z,1)-1\).
The displayed native equations \(K(f)=Q(f)=0\) give an actual invisible
subgroup element with its existing central-defect intertwining witness.

Source: derived here.
-/
def productActionInvisibleCoefficient (z : M) (hz : ∀ m : M, z * m = m * z)
    {X Y : Action C P} (f : X ⟶ Y)
    (hk : kernel.map (firstLoopActionDefect z hz X) (firstLoopActionDefect z hz Y) f f
      (firstLoopActionDefect_coefficient_square z hz f) = 0)
    (hq : cokernel.map (firstLoopActionDefect z hz X) (firstLoopActionDefect z hz Y) f f
      (firstLoopActionDefect_coefficient_square z hz f) = 0) :
    invisibleCoefficients (firstLoopActionDefect z hz X) (firstLoopActionDefect z hz Y) :=
  ⟨f, (mem_invisibleCoefficients_iff _ _ f
    (firstLoopActionDefect_coefficient_square z hz f)).mpr ⟨hk, hq⟩⟩

/-- **The original action coefficient has its actual native middle factor.**
Fix an arbitrary ring \(R\), monoids \(M,N\), and central \(z\in M\).
Objects \(X,Y\) belong to the original product-action category
\(\mathrm{Action}(\mathrm{ModuleCat}\,R)(M\times N)\), with original module carriers.

For original \(f\) with \(K(f)=Q(f)=0\), classification gives
\(m_f:\mathrm{coim}\,d_X\to\mathrm{im}\,d_Y\) in the original action category.
Both original action loops and the native coefficient are retained.

Source: derived here.
-/
def productActionMiddle (z : M) (hz : ∀ m : M, z * m = m * z)
    {X Y : Action C P} (f : X ⟶ Y)
    (hk : kernel.map (firstLoopActionDefect z hz X) (firstLoopActionDefect z hz Y) f f
      (firstLoopActionDefect_coefficient_square z hz f) = 0)
    (hq : cokernel.map (firstLoopActionDefect z hz X) (firstLoopActionDefect z hz Y) f f
      (firstLoopActionDefect_coefficient_square z hz f) = 0) :
    Abelian.coimage (firstLoopActionDefect z hz X) ⟶
      Abelian.image (firstLoopActionDefect z hz Y) :=
  invisibleMiddleAddMonoidHom _ _ (productActionInvisibleCoefficient z hz f hk hq)

/-- **The actual product-action middle factor recovers the original coefficient.**
Fix an arbitrary ring \(R\), monoids \(M,N\), and central \(z\in M\).
Objects \(X,Y\) belong to the original product-action category
\(\mathrm{Action}(\mathrm{ModuleCat}\,R)(M\times N)\), with original module carriers.

The native equation is \(\pi_{d_X}m_f\iota_{d_Y}=f\), in the original
product-action category, with the original source, target and both action structures.

Source: derived here.
-/
theorem productActionMiddle_fac (z : M) (hz : ∀ m : M, z * m = m * z)
    {X Y : Action C P} (f : X ⟶ Y)
    (hk : kernel.map (firstLoopActionDefect z hz X) (firstLoopActionDefect z hz Y) f f
      (firstLoopActionDefect_coefficient_square z hz f) = 0)
    (hq : cokernel.map (firstLoopActionDefect z hz X) (firstLoopActionDefect z hz Y) f f
      (firstLoopActionDefect_coefficient_square z hz f) = 0) :
    Abelian.coimage.π (firstLoopActionDefect z hz X) ≫ productActionMiddle z hz f hk hq ≫
      Abelian.image.ι (firstLoopActionDefect z hz Y) = f :=
  invisibleMiddleAddMonoidHom_fac _ _ (productActionInvisibleCoefficient z hz f hk hq)

/-- **The actual middle map retains the independent second action.**
Fix an arbitrary ring \(R\), monoids \(M,N\), and central \(z\in M\).
Objects \(X,Y\) belong to the original product-action category
\(\mathrm{Action}(\mathrm{ModuleCat}\,R)(M\times N)\), with original module carriers.

For \(n\in N\), original \(q\in(\mathrm{coim}\,d_X).V\), and any
actual middle action morphism \(m\), one has \(m(\rho(1,n)q)=\rho(1,n)m(q)\).
This uses its native action intertwining, rather than scalar commutativity.

Source: derived here.
-/
theorem productActionMiddle_second_value (z : M) (hz : ∀ m : M, z * m = m * z)
    {X Y : Action C P}
    (m : Abelian.coimage (firstLoopActionDefect z hz X) ⟶
      Abelian.image (firstLoopActionDefect z hz Y)) (n : N)
    (q : (Abelian.coimage (firstLoopActionDefect z hz X)).V) :
    m.hom (((Abelian.coimage (firstLoopActionDefect z hz X)).ρ (1, n)).asHom q) =
      ((Abelian.image (firstLoopActionDefect z hz Y)).ρ (1, n)).asHom (m.hom q) :=
  congrArg (fun f : (Abelian.coimage (firstLoopActionDefect z hz X)).V ⟶
      (Abelian.image (firstLoopActionDefect z hz Y)).V => f q) (m.comm (1, n))

end MathlibExt.BoundaryInvisible
