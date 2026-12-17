/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Rep.InvariantsRingAdjunction

/-!
# Canonical specialization to the existing commutative invariant functors

For commutative $R$, the Ring fixed-point kernel intersection and the existing
invariant submodule consist of the same original vectors. The identity on those
vectors gives natural isomorphisms of the fixed-point coefficient functors and
the normal quotient-action functors. Both directions preserve the original
group action and coefficient maps.

Source: derived here.
-/

@[expose] public section

universe w u v

namespace Representation

noncomputable section

variable {R : Type u} [CommRing R] {G : Type v} [Group G]
variable {V : Type w} [AddCommGroup V] [Module R V]

/-- **The Ring kernel intersection has the original commutative fixed vectors.**
For the same $\rho$, the identity vector gives an $R$-linear equivalence
between its Ring fixed submodule and its existing invariant submodule.

Source: derived here. -/
def invariantsRingNativeEquiv (ρ : Representation R G V) :
    invariantsRing ρ ≃ₗ[R] invariants ρ where
  toFun x := ⟨x.val, (mem_invariants _ _).2 ((mem_invariantsRing _ _).1 x.property)⟩
  invFun x := ⟨x.val, (mem_invariantsRing _ _).2 ((mem_invariants _ _).1 x.property)⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl
  map_add' x y := by
    apply Subtype.ext
    rfl
  map_smul' r x := by
    apply Subtype.ext
    rfl

end

end Representation

namespace Rep

open CategoryTheory Representation

noncomputable section

variable {R : Type u} [CommRing R] {G : Type v} [Group G]

/-- **The Ring coefficient functor specializes naturally to existing invariants.**
For commutative $R$, the identity on the original coefficient vectors gives
$( - )^G_{\mathrm{Ring}}\cong( - )^G_{\mathrm{existing}}$ as module functors.

Source: derived here. -/
def invariantsRingFunctorNativeIso :
    (invariantsRingFunctor R G : Rep.{w} R G ⥤ ModuleCat.{w} R) ≅
      invariantsFunctor R G :=
  NatIso.ofComponents (fun A => (invariantsRingNativeEquiv A.ρ).toModuleIso) (by
    intro A B f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl)

variable (N : Subgroup G) [N.Normal]

/-- **The Ring normal-action object specializes to the existing quotient action.**
For commutative $R$, the identity on the actual $N$-fixed vectors gives an
isomorphism of the two original $G/N$-representations attached to $A$.

Source: derived here. -/
def normalInvariantsRingNativeObjIso (A : Rep.{w} R G) :
    (normalInvariantsRingFunctor R N).obj A ≅
      (quotientToInvariantsFunctor R N).obj A where
  hom := ofHom ⟨(invariantsRingNativeEquiv (A.ρ.comp N.subtype)).toLinearMap, fun g => by
    refine QuotientGroup.induction_on g ?_
    intro g
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl⟩
  inv := ofHom ⟨(invariantsRingNativeEquiv (A.ρ.comp N.subtype)).symm.toLinearMap, fun g => by
    refine QuotientGroup.induction_on g ?_
    intro g
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl⟩
  hom_inv_id := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl
  inv_hom_id := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

/-- **Normal Ring invariants specialize naturally to the existing functor.**
For commutative $R$, the original-vector object isomorphisms give
$( - )^N_{\mathrm{Ring}}\cong( - )^N_{\mathrm{existing}}$ naturally in all
$G$-equivariant coefficient maps.

Source: derived here. -/
def normalInvariantsRingFunctorNativeIso :
    (normalInvariantsRingFunctor R N : Rep.{w} R G ⥤ Rep.{w} R (G ⧸ N)) ≅
      quotientToInvariantsFunctor R N :=
  NatIso.ofComponents (normalInvariantsRingNativeObjIso N) (by
    intro A B f
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl)

/-- **The forward specialization preserves every original fixed vector.**
For $a\in A^N_{\mathrm{Ring}}$, its image in the existing submodule has coefficient $a$.

Source: derived here. -/
@[simp] lemma normalInvariantsRingNative_hom_val (A : Rep.{w} R G)
    (a : (normalInvariantsRingFunctor R N).obj A) :
    (((normalInvariantsRingFunctorNativeIso N).app A).hom.hom a).val = a.val := rfl

/-- **The inverse specialization preserves every original fixed vector.**
For $a$ in the existing $N$-fixed submodule, its Ring-specialization inverse has
the same original coefficient $a$.

Source: derived here. -/
@[simp] lemma normalInvariantsRingNative_inv_val (A : Rep.{w} R G)
    (a : (quotientToInvariantsFunctor R N).obj A) :
    (((normalInvariantsRingFunctorNativeIso N).app A).inv.hom a).val = a.val := rfl

end

end Rep
