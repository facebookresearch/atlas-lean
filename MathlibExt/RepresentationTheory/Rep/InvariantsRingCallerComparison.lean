/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Rep.InvariantsRingNativeComparison
public import MathlibExt.RepresentationTheory.Rep.NormalInvariantsComposition

/-!
# Original coefficient maps compare the Ring and commutative inflation callers

When $R$ is commutative, the original-vector specialization isomorphisms commute
with the existing inflation unit, counit, adjunction hom equivalence, and
successive-invariants comparison. These equations compare the original maps
without selecting a replacement module or quotient action.

Source: derived here.
-/

@[expose] public section

universe w u v

namespace Rep

open CategoryTheory Representation

noncomputable section

variable {R : Type u} [CommRing R] {G : Type v} [Group G]
variable (N : Subgroup G) [N.Normal]

/-- **Specialization preserves the original inflation unit.** For every
$B\in\operatorname{Rep}_R(G/N)$, the Ring unit followed by the original-vector
specialization equals the existing unit $B\to(q^*B)^N$.

Source: derived here. -/
lemma normalInvariantsRing_unit_compare (B : Rep.{w} R (G ⧸ N)) :
    (normalInvariantsRingUnit N).app B ≫
      ((normalInvariantsRingFunctorNativeIso N).app
        ((resFunctor (QuotientGroup.mk' N)).obj B)).hom =
      (normalInvariantsUnit N).app B := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro b
  apply Subtype.ext
  rfl

/-- **Specialization preserves the original inflation counit.** For every
$A\in\operatorname{Rep}_R(G)$, inflation of the specialization followed by
the existing fixed-point inclusion equals the Ring fixed-point inclusion.

Source: derived here. -/
lemma normalInvariantsRing_counit_compare (A : Rep.{w} R G) :
    (resFunctor (QuotientGroup.mk' N)).map
        ((normalInvariantsRingFunctorNativeIso N).app A).hom ≫
      (normalInvariantsCounit N).app A = (normalInvariantsRingCounit N).app A := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro a
  rfl

/-- **Specialization preserves the original adjunct of every coefficient map.**
For $f:q^*B\to A$, the Ring adjunct followed by the specialization equals
the existing adjunct, and both retain the original value $f(b)$.

Source: derived here. -/
lemma normalInvariantsRing_homEquiv_compare (B : Rep.{w} R (G ⧸ N))
    (A : Rep.{w} R G) (f : (resFunctor (QuotientGroup.mk' N)).obj B ⟶ A) :
    (normalInvariantsRingAdjunction N).homEquiv B A f ≫
      ((normalInvariantsRingFunctorNativeIso N).app A).hom =
      (normalInvariantsAdjunction N).homEquiv B A f := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro b
  apply Subtype.ext
  rfl

/-- **Both stages of successive fixed points specialize by the original vector.**
For commutative $R$, first specializing $A^N$ and then its $G/N$-fixed
submodule gives a natural isomorphism between the two successive-invariant functors.

Source: derived here. -/
def normalInvariantsRingNestedNativeIso :
    (normalInvariantsRingFunctor R N : Rep.{w} R G ⥤ Rep.{w} R (G ⧸ N)) ⋙
        invariantsRingFunctor R (G ⧸ N) ≅
      quotientToInvariantsFunctor R N ⋙ invariantsFunctor R (G ⧸ N) :=
  isoWhiskerRight (normalInvariantsRingFunctorNativeIso N)
      (invariantsRingFunctor R (G ⧸ N)) ≪≫
    isoWhiskerLeft (quotientToInvariantsFunctor R N)
      (invariantsRingFunctorNativeIso (R := R) (G := G ⧸ N))

/-- **Successive-invariant specialization commutes with the original comparison.**
For every $A$, the Ring comparison to $A^G$ followed by its specialization
equals successive specialization followed by the existing comparison
$(A^N)^{G/N}\to A^G$.

Source: derived here. -/
lemma normalInvariantsRing_composition_compare :
    (normalInvariantsRingCompositionIso (R := R) N).hom ≫
        (invariantsRingFunctorNativeIso (R := R) (G := G)).hom =
      (normalInvariantsRingNestedNativeIso N).hom ≫
        (normalInvariantsCompositionIso N).hom := by
  apply NatTrans.ext'
  funext A
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  rfl

end

end Rep
