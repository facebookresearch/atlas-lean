/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Rep.NormalInvariantsGroupMap

/-!
# Normal-fixed restriction when the subgroup image is the whole normal subgroup

Suppose $\phi:H\to G$ carries $M\trianglelefteq H$ into $N\trianglelefteq G$
and every element of $N$ is the image of an element of $M$. Then a vector of
$\phi^*A$ is $M$-fixed exactly when its original coefficient is $N$-fixed.
The resulting inverse to the original restriction comparison is the same vector
with its $N$-fixed witness, and is natural in $A$.

In particular, this applies to a surjective $\phi$ and $M=\phi^{-1}(N)$.

Source: derived here.
-/

@[expose] public section

universe w u v v'

namespace Rep

open CategoryTheory

noncomputable section

variable {R : Type u} [CommRing R]
variable {G : Type v} [Group G] {H : Type v'} [Group H]
variable (φ : H →* G) (M : Subgroup H) [M.Normal] (N : Subgroup G) [N.Normal]
variable (hMN : M ≤ N.comap φ)
variable (hNM : ∀ n : N, ∃ m : M, φ m.val = n.val)

/-- **Surjectivity onto the normal subgroup supplies the inverse comparison.**
If $\phi(M)=N$, every $M$-fixed vector of $\phi^*A$ is $N$-fixed in $A$.
The inverse map $(\phi^*A)^M\to\bar\phi^*(A^N)$ retains the original vector,
and is natural in coefficient maps.

Source: derived here. -/
def normalInvariantsGroupInverse :
    (resFunctor φ : Rep.{w} R G ⥤ Rep.{w} R H) ⋙ quotientToInvariantsFunctor R M ⟶
      quotientToInvariantsFunctor R N ⋙ resFunctor (QuotientGroup.map M N φ hMN) where
  app A := ofHom ⟨(Representation.invariants
    (((resFunctor φ).obj A).ρ.comp M.subtype)).subtype.codRestrict
      (Representation.invariants (A.ρ.comp N.subtype)) (by
        intro a n
        obtain ⟨m, hm⟩ := hNM n
        have h := a.property m
        change A.ρ (φ m.val) a.val = a.val at h
        rw [hm] at h
        exact h), fun g => by
          refine QuotientGroup.induction_on g ?_
          intro h
          apply LinearMap.ext
          intro a
          apply Subtype.ext
          rfl⟩
  naturality {A B} f := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

/-- **The inverse restriction map keeps the original coefficient.** For
$a\in(\phi^*A)^M$ with $\phi(M)=N$, its inverse image in $A^N$ has coefficient $a$.

Source: derived here. -/
@[simp] lemma normalInvariantsGroupInverse_apply (A : Rep.{w} R G)
    (a : (quotientToInvariantsFunctor R M).obj ((resFunctor φ).obj A)) :
    (((normalInvariantsGroupInverse φ M N hMN hNM).app A).hom a).val = a.val := rfl

/-- **The normal-fixed restriction comparison is an isomorphism onto the image.**
Under $\phi(M)=N$, the original vector inclusion and its inverse give a natural
isomorphism $(-)^N\,;\,\bar\phi^*\cong\phi^*\,;\,(-)^M$, written as functors
from $\operatorname{Rep}_R(G)$ to $\operatorname{Rep}_R(H/M)$.

Source: derived here. -/
def normalInvariantsGroupIso :
    (quotientToInvariantsFunctor R N : Rep.{w} R G ⥤ Rep.{w} R (G ⧸ N)) ⋙
        resFunctor (QuotientGroup.map M N φ hMN) ≅
      resFunctor φ ⋙ quotientToInvariantsFunctor R M where
  hom := normalInvariantsGroupComparison φ M N hMN
  inv := normalInvariantsGroupInverse φ M N hMN hNM
  hom_inv_id := by
    apply NatTrans.ext'
    funext A
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl
  inv_hom_id := by
    apply NatTrans.ext'
    funext A
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

/-- **The actual normal-image comparison is independent of preimage choices.**
If two witnesses establish $\phi(M)=N$, they produce the same inverse
transformation, because both keep every original coefficient vector.

Source: derived here. -/
lemma normalInvariantsGroupInverse_witness_independent
    (hNM' : ∀ n : N, ∃ m : M, φ m.val = n.val) :
    normalInvariantsGroupInverse φ M N hMN hNM =
      normalInvariantsGroupInverse φ M N hMN hNM' := by
  apply NatTrans.ext'
  funext A
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  rfl

/-- **Surjective group restriction commutes with full inverse-image invariants.**
For surjective $\phi:H\to G$, the normal subgroup $M=\phi^{-1}(N)$ maps onto
$N$, so the actual comparison
$\bar\phi^*(A^N)\to(\phi^*A)^{\phi^{-1}(N)}$ is a natural isomorphism.

Source: derived here. -/
def normalInvariantsGroupIsoOfSurjective (hφ : Function.Surjective φ) :
    (quotientToInvariantsFunctor R N : Rep.{w} R G ⥤ Rep.{w} R (G ⧸ N)) ⋙
        resFunctor (QuotientGroup.map (N.comap φ) N φ le_rfl) ≅
      resFunctor φ ⋙ quotientToInvariantsFunctor R (N.comap φ) :=
  normalInvariantsGroupIso φ (N.comap φ) N le_rfl (by
    intro n
    obtain ⟨h, hh⟩ := hφ n.val
    exact ⟨⟨h, by change φ h ∈ N; rw [hh]; exact n.property⟩, hh⟩)

end

end Rep
