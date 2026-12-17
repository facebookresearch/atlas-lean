/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionHomCocycles

/-!
**Adjunction on genuine Hom cohomology classes for arbitrary target complexes.**

Let $F\dashv G$ be additive between preadditive categories, $K$ an
integer cochain complex in $C$, and $L$ an integer cochain complex in $D$.
The native Hom cohomology class group is the quotient of the actual cocycle
subgroup by the actual outgoing differential image. The coefficientwise
adjunction maps those subgroups onto one another; native quotient congruence
therefore gives the class adjunction in every integer degree.

The target is the original complex $G(L)$, with its earned additive mapped
complex structure. No desired homology object, support bound or exactness of
either functor is supplied as an input.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive]
  (adj : F ⊣ G) (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)

/-- **Native quotient of the actual Hom cocycle adjunction.**

For every integer degree $n$, native quotient congruence induces
$H^n\operatorname{Hom}(F(K),L)\simeq H^n\operatorname{Hom}(K,G(L))$
from the constructed cocycle bijection and proven boundary-image equality.
Both sides are the existing Hom cohomology class groups.

Source: derived here.
-/
def adjunctionHomClassAddEquiv (n : ℤ) :
    letI : G.Additive := adj.right_adjoint_additive
    CohomologyClass ((F.mapHomologicalComplex (.up ℤ)).obj K) L n ≃+
      CohomologyClass K ((G.mapHomologicalComplex (.up ℤ)).obj L) n := by
  letI : G.Additive := adj.right_adjoint_additive
  exact QuotientAddGroup.congr (adjunctionHomCocycleAddEquiv adj K L n)
    (adjunctionHomCocycleAddEquiv_coboundaries_map adj K L n)

/-- **The class adjunction reads the original cocycle representative.**

For a native cocycle $z:F(K)\to L$ of integer degree $n$, its quotient
class maps to the quotient class of the actual coefficientwise adjoint cocycle.

Source: derived here.
-/
theorem adjunctionHomClassAddEquiv_mk (n : ℤ)
    (z : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    adjunctionHomClassAddEquiv adj K L n (CohomologyClass.mk z) =
      CohomologyClass.mk (adjunctionHomCocycleAddEquiv adj K L n z) := rfl

/-- **The inverse class adjunction reads the inverse cocycle representative.**

For a native degree-$n$ cocycle $z:K\to G(L)$, the inverse quotient
class map is the class of the actual inverse coefficientwise adjoint cocycle.

Source: derived here.
-/
theorem adjunctionHomClassAddEquiv_symm_mk (n : ℤ) :
    letI : G.Additive := adj.right_adjoint_additive
    ∀ z : Cocycle K ((G.mapHomologicalComplex (.up ℤ)).obj L) n,
      (adjunctionHomClassAddEquiv adj K L n).symm (CohomologyClass.mk z) =
        CohomologyClass.mk ((adjunctionHomCocycleAddEquiv adj K L n).symm z) := by
  letI : G.Additive := adj.right_adjoint_additive
  intro z
  rfl

/-- **The original Hom class vanishes exactly when the adjoint class does.**

For a cocycle $z:F(K)\to L$ of integer degree $n$, the class $[z]$
is zero if and only if the class of its coefficientwise adjoint is zero.
This reflects membership in the actual signed differential image.

Source: derived here.
-/
theorem adjunctionHomClassAddEquiv_mk_eq_zero_iff (n : ℤ)
    (z : Cocycle ((F.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    CohomologyClass.mk (adjunctionHomCocycleAddEquiv adj K L n z) = 0 ↔
      CohomologyClass.mk z = 0 := by
  rw [← adjunctionHomClassAddEquiv_mk]
  constructor
  · intro h
    apply (adjunctionHomClassAddEquiv adj K L n).injective
    rw [map_zero]
    exact h
  · intro h
    rw [h, map_zero]

end CochainComplex.HomComplex
