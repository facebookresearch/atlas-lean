/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# **The original degree-zero cohomology as a coefficient right adjoint**

For an arbitrary group \(G\) over a commutative ring \(k\), the native charts
\(H^0(G,A)\cong A^G\) are natural in every coefficient map. They transport the existing
adjunction \(\mathrm{Triv}\dashv(-)^G\) to the actual functor \(A\mapsto H^0(G,A)\).
This gives preservation of kernels and limits for that original cohomology functor.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- **The native degree-zero charts form a coefficient natural isomorphism.**
The components \(H^0(G,A)\cong A^G\) satisfy \(H^0(f)\gg e_B=e_A\gg f^G\)
for each actual \(f:A\to B\).

Source: derived here. -/
def H0InvariantsNatIso : functor k G 0 ≅ Rep.invariantsFunctor k G :=
  NatIso.ofComponents (fun A => H0Iso A) (fun {A B} f => map_id_comp_H0Iso_hom f)

/-- **The trivial-representation adjunction has the original degree-zero target.**
The existing invariants adjunction transports to
\(\mathrm{Triv}:\mathrm{Mod}_k\rightleftarrows\mathrm{Rep}_k(G):H^0(G,-)\).

Source: derived here. -/
def trivialH0Adjunction : Rep.trivialFunctor k G ⊣ functor k G 0 :=
  (Rep.invariantsAdjunction k G).ofNatIsoRight (H0InvariantsNatIso (k := k) (G := G)).symm

/-- **The actual degree-zero cohomology functor is a right adjoint.**
The original functor \(H^0(G,-)\) preserves limits through \(\mathrm{Triv}\dashv H^0(G,-)\).

Source: derived here. -/
instance H0Functor_isRightAdjoint : (functor k G 0).IsRightAdjoint :=
  (trivialH0Adjunction (k := k) (G := G)).isRightAdjoint

end groupCohomology
