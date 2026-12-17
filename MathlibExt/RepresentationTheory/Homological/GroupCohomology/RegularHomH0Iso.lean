/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# **The actual regular-Hom degree-zero coefficient model**

Let \(k\) be a commutative ring, \(G\) an arbitrary group, and \(A\) a representation.
The original internal-Hom representation \(\operatorname{Hom}_k(k[G],A)\) has
degree-zero cohomology equal to its invariant linear maps. The existing intertwining
equivalence and regular-generator equivalence give
\(H^0(G,\operatorname{Hom}_k(k[G],A))\cong A\). Its reader evaluates an invariant
regular linear map at \([1]\); its inverse is the original map \([g]\mapsto g a\).
No finiteness or group-order condition is used.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- **The original regular-Hom cohomology has the actual coefficient module as its target.**
The isomorphism \(H^0(G,\operatorname{Hom}_k(k[G],A))\cong A\) composes the native
degree-zero invariant chart, intertwining-map chart and original regular-generator chart.

Source: derived here. -/
def regularHomH0Iso (A : Rep.{u} k G) :
    groupCohomology ((Rep.ihom (Rep.leftRegular k G)).obj A) 0 ≅ ModuleCat.of k A :=
  H0Iso _ ≪≫
    (Representation.invariantsEquivIntertwiningMap (Rep.leftRegular k G).ρ A.ρ).toModuleIso ≪≫
    (Rep.homLinearEquiv (Rep.leftRegular k G) A).symm.toModuleIso ≪≫
    (Rep.leftRegularHomEquiv A).toModuleIso

/-- **The original regular-Hom class reader is evaluation at the identity basis vector.**
For \(z\in H^0(G,\operatorname{Hom}_k(k[G],A))\), the reader is
\((H^0\cong\mathrm{Inv})(z)([1])\).

Source: derived here. -/
theorem regularHomH0Iso_hom_apply (A : Rep.{u} k G)
    (z : groupCohomology ((Rep.ihom (Rep.leftRegular k G)).obj A) 0) :
    (regularHomH0Iso A).hom z =
      ((H0Iso ((Rep.ihom (Rep.leftRegular k G)).obj A)).hom z).val
        (MonoidAlgebra.single (1 : G) (1 : k)) := by
  simp [regularHomH0Iso, Rep.leftRegularHomEquiv,
    Representation.invariantsEquivIntertwiningMap, Representation.leftRegularMapEquiv]

/-- **The inverse original regular-Hom class has its actual generator values.**
For \(a\in A\), its invariant regular linear map sends \([g]\) to \(g a\).

Source: derived here. -/
theorem regularHomH0Iso_inv_generator (A : Rep.{u} k G) (a : A) (g : G) :
    ((H0Iso ((Rep.ihom (Rep.leftRegular k G)).obj A)).hom
      ((regularHomH0Iso A).inv a)).val (MonoidAlgebra.single g (1 : k)) = A.ρ g a := by
  simp [regularHomH0Iso, Representation.invariantsEquivIntertwiningMap,
    Rep.leftRegularHomEquiv_symm_single]

/-- **The actual coefficient module is read back from the inverse regular-Hom class.**
For every \(a\in A\), the original class and reader satisfy \(e_A(e_A^{-1}a)=a\).

Source: derived here. -/
theorem regularHomH0Iso_roundtrip (A : Rep.{u} k G) (a : A) :
    (regularHomH0Iso A).hom ((regularHomH0Iso A).inv a) = a := by
  exact congrArg (fun f => f a) (regularHomH0Iso A).inv_hom_id

end groupCohomology
