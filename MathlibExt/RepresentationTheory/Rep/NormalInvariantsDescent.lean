/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Rep.NormalInvariantsInjectives

/-!
# Quotient descent and the actual normal-invariant counit

For $N\trianglelefteq G$, a representation $A$ descends to $G/N$ exactly when
$N$ fixes every coefficient vector. In that case the actual fixed-point
inclusion $q^*(A^N)\to A$ is an isomorphism, with inverse $a\mapsto a$ equipped
with its fixed-point witness. The existing quotient representation on $A$
inflates to the original action. These statements identify the image of
inflation without imposing any injectivity or finite-group hypothesis.

Source: derived here.
-/

@[expose] public section

universe w u v

namespace Rep

open CategoryTheory

noncomputable section

variable {R : Type u} [CommRing R] {G : Type v} [Group G]
variable (N : Subgroup G) [N.Normal]

/-- **A trivial normal action supplies the actual inverse counit.** If $N$
fixes every vector of $A$, the map $A\to q^*(A^N)$ sends $a$ to the same
coefficient equipped with its original $N$-fixed witness.

Source: derived here. -/
def normalInvariantsCounitInverse (A : Rep.{w} R G)
    [Representation.IsTrivial (A.ρ.comp N.subtype)] :
    A ⟶ (resFunctor (QuotientGroup.mk' N)).obj
      ((quotientToInvariantsFunctor R N).obj A) :=
  ofHom ⟨(LinearMap.id : A →ₗ[R] A).codRestrict
    (Representation.invariants (A.ρ.comp N.subtype)) (by
      intro a n
      exact Representation.isTrivial_apply _ n a), fun g => by
        apply LinearMap.ext
        intro a
        apply Subtype.ext
        rfl⟩

/-- **The inverse counit retains every original vector.** When $N$ acts
trivially on $A$, the original coefficient of $\epsilon_A^{-1}(a)$ is $a$.

Source: derived here. -/
@[simp] lemma normalInvariantsCounitInverse_apply (A : Rep.{w} R G)
    [Representation.IsTrivial (A.ρ.comp N.subtype)] (a : A) :
    ((normalInvariantsCounitInverse N A).hom a).val = a := rfl

/-- **A trivial normal action makes the actual counit invertible.** If
$N$ fixes every vector of $A$, the fixed-point inclusion and original vector
map are mutually inverse, giving $q^*(A^N)\cong A$.

Source: derived here. -/
def normalInvariantsCounitIso (A : Rep.{w} R G)
    [Representation.IsTrivial (A.ρ.comp N.subtype)] :
    (resFunctor (QuotientGroup.mk' N)).obj
      ((quotientToInvariantsFunctor R N).obj A) ≅ A where
  hom := (normalInvariantsCounit N).app A
  inv := normalInvariantsCounitInverse N A
  hom_inv_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl
  inv_hom_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    rfl

/-- **An epic fixed-point counit forces the normal action to be trivial.**
If $q^*(A^N)\to A$ is epic, every original vector is the image of an
$N$-fixed vector, so $\rho(n)=\operatorname{id}_A$ for all $n\in N$.

Source: derived here. -/
lemma normalInvariants_trivial_of_epic_counit (A : Rep.{w} R G)
    [Epi ((normalInvariantsCounit N).app A)] :
    Representation.IsTrivial (A.ρ.comp N.subtype) where
  out n := by
    apply LinearMap.ext
    intro a
    obtain ⟨b, hb⟩ := (Rep.epi_iff_surjective
      ((normalInvariantsCounit N).app A)).1 inferInstance a
    change A.ρ n.val a = a
    rw [← hb]
    exact b.property n

/-- **The actual counit is invertible exactly for a trivial normal action.**
For every $A\in\operatorname{Rep}_R(G)$,
$\epsilon_A\text{ is an isomorphism}\ \Longleftrightarrow\ N\text{ fixes }A$.
The implication to triviality uses the actual coefficient surjectivity of $\epsilon_A$.

Source: derived here. -/
lemma normalInvariantsCounit_isIso_iff (A : Rep.{w} R G) :
    IsIso ((normalInvariantsCounit N).app A) ↔
      Representation.IsTrivial (A.ρ.comp N.subtype) := by
  constructor
  · intro h
    letI := h
    exact normalInvariants_trivial_of_epic_counit N A
  · intro h
    letI := h
    exact (normalInvariantsCounitIso N A).isIso_hom

/-- **The existing quotient action inflates to the original representation.**
If $N$ acts trivially on $A$, the representation $\bar A$ with action
$\bar\rho(qg)=\rho(g)$ satisfies $q^*\bar A\cong A$ by the identity on
the original coefficient module.

Source: derived here. -/
def normalQuotientDescentIso (A : Rep.{w} R G)
    [Representation.IsTrivial (A.ρ.comp N.subtype)] :
    (resFunctor (QuotientGroup.mk' N)).obj (Rep.of (A.ρ.ofQuotient N)) ≅ A where
  hom := ofHom ⟨LinearMap.id, fun g => by
    apply LinearMap.ext
    intro a
    rfl⟩
  inv := ofHom ⟨LinearMap.id, fun g => by
    apply LinearMap.ext
    intro a
    rfl⟩
  hom_inv_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    rfl
  inv_hom_id := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    rfl

end

end Rep
