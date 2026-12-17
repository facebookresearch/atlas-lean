/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.InvariantsRing

/-!
# Coefficient-natural fixed points and normal quotient representations over rings

For an arbitrary ring $R$, the actual kernel-intersection fixed submodules
define an additive functor $\operatorname{Rep}_R(G)\to R\text{-}\operatorname{Mod}$.
For $N\trianglelefteq G$, their quotient actions define an additive functor
$\operatorname{Rep}_R(G)\to\operatorname{Rep}_R(G/N)$. Every coefficient map is
the restriction of the original linear map to the original fixed vectors.

Source: derived here.
-/

@[expose] public section

universe w u v

namespace Rep

open CategoryTheory Representation

noncomputable section

variable (R : Type u) [Ring R] (G : Type v) [Group G]

/-- **Actual fixed-point submodules are functorial over any ring.** The functor
$A\mapsto A^G$ sends a coefficient map $f:A\to B$ to its restriction
$f^G:A^G\to B^G$ on the original vectors.

Source: derived here. -/
def invariantsRingFunctor : Rep.{w} R G ⥤ ModuleCat.{w} R where
  obj A := ModuleCat.of R (invariantsRing A.ρ)
  map {A B} f := ModuleCat.ofHom
    ((f.hom.toLinearMap.comp (invariantsRing A.ρ).subtype).codRestrict
      (invariantsRing B.ρ) (by
        intro a
        apply (mem_invariantsRing _ _).2
        intro g
        have ha := (mem_invariantsRing _ a.val).1 a.property g
        simpa only [ha] using (Rep.hom_comm_apply f g a.val).symm))
  map_id A := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

/-- **The fixed-point coefficient functor is additive over any ring.** For
original maps $f,g:A\to B$, one has $(f+g)^G=f^G+g^G$.

Source: derived here. -/
instance invariantsRingFunctor_additive :
    (invariantsRingFunctor R G : Rep.{w} R G ⥤ ModuleCat.{w} R).Additive where
  map_add {A B} {f g} := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

variable {G} (N : Subgroup G) [N.Normal]

/-- **Normal fixed points and quotient actions form an actual Ring functor.**
The functor $A\mapsto A^N$ to $\operatorname{Rep}_R(G/N)$ uses the existing
quotient action and restricts every original coefficient map to fixed vectors.

Source: derived here. -/
def normalInvariantsRingFunctor : Rep.{w} R G ⥤ Rep.{w} R (G ⧸ N) where
  obj A := Rep.of (quotientToInvariantsRing A.ρ N)
  map {A B} f := Rep.ofHom
    ⟨((invariantsRingFunctor R N).map ((resFunctor N.subtype).map f)).hom, fun g => by
      refine QuotientGroup.induction_on g ?_
      intro g
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      exact Rep.hom_comm_apply f g a.val⟩
  map_id A := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl
  map_comp f g := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

/-- **Normal-invariant coefficient maps are additive over any ring.** For
the original coefficient maps, $(f+g)^N=f^N+g^N$ on the same normal fixed submodules.

Source: derived here. -/
instance normalInvariantsRingFunctor_additive :
    (normalInvariantsRingFunctor R N : Rep.{w} R G ⥤ Rep.{w} R (G ⧸ N)).Additive where
  map_add {A B} {f g} := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

/-- **The normal-invariant map reads the original coefficient map.** For
$a\in A^N$ and $f:A\to B$, the vector underlying $f^N(a)$ is $f(a)$.

Source: derived here. -/
@[simp] lemma normalInvariantsRingFunctor_map_val {A B : Rep.{w} R G} (f : A ⟶ B)
    (a : (normalInvariantsRingFunctor R N).obj A) :
    (((normalInvariantsRingFunctor R N).map f).hom a).val = f.hom a.val := rfl

/-- **The normal quotient action reads the original group action.** For
$g\in G$ and $a\in A^N$, the vector underlying $q(g)a$ is $\rho_A(g)a$.

Source: derived here. -/
@[simp] lemma normalInvariantsRingFunctor_action_val (A : Rep.{w} R G) (g : G)
    (a : (normalInvariantsRingFunctor R N).obj A) :
    (((normalInvariantsRingFunctor R N).obj A).ρ (g : G ⧸ N) a).val = A.ρ g a.val := rfl

end

end Rep
