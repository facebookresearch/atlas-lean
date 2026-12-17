/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Inflation and invariants of a normal subgroup

Let $R$ be a commutative ring, $G$ a group and $N\trianglelefteq G$. Write
$q:G\to G/N$ for the quotient homomorphism. Inflation is the restriction functor
$q^*:\operatorname{Rep}_R(G/N)\to\operatorname{Rep}_R(G)$, and the normal-invariants
functor sends $A$ to its actual fixed-point submodule $A^N$, with its quotient action.
The unit $b\mapsto b$ and counit $a\mapsto a$ give $q^*\dashv(-)^N$.

The coefficient modules and the group may be infinite. The maps below use the
existing restriction and quotient-invariants functors.

Source: derived here.
-/

@[expose] public section

universe w u v

namespace Rep

open CategoryTheory

noncomputable section

variable {R : Type u} [CommRing R] {G : Type v} [Group G]
variable (N : Subgroup G) [N.Normal]

/-- **The inflation unit is the original coefficient vector.** For
$B\in\operatorname{Rep}_R(G/N)$, every $b\in B$ is fixed by $N$ after inflation,
so $\eta_B:B\to(q^*B)^N$ is $b\mapsto b$. These maps are natural in $B$.

Source: derived here. -/
def normalInvariantsUnit :
    𝟭 (Rep.{w} R (G ⧸ N)) ⟶
      resFunctor (QuotientGroup.mk' N) ⋙ quotientToInvariantsFunctor R N where
  app B := ofHom ⟨(LinearMap.id : B →ₗ[R] B).codRestrict
    (Representation.invariants
      (((resFunctor (QuotientGroup.mk' N)).obj B).ρ.comp N.subtype)) (by
        intro b n
        change B.ρ ((n : G) : G ⧸ N) b = b
        rw [(QuotientGroup.eq_one_iff (n : G)).2 n.property]
        simp), fun g => by
      refine QuotientGroup.induction_on g ?_
      intro g
      apply LinearMap.ext
      intro b
      apply Subtype.ext
      rfl⟩
  naturality {A B} f := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

/-- **The inflation counit is the fixed-point inclusion.** For
$A\in\operatorname{Rep}_R(G)$, the map $\epsilon_A:q^*(A^N)\to A$ is the
inclusion of the actual submodule $A^N\subseteq A$, natural in coefficient maps.

Source: derived here. -/
def normalInvariantsCounit :
    quotientToInvariantsFunctor R N ⋙ resFunctor (QuotientGroup.mk' N) ⟶
      𝟭 (Rep.{w} R G) where
  app A := ofHom (A.ρ.quotientToInvariants_lift N)
  naturality {A B} f := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    rfl

/-- **Inflation is left adjoint to normal-subgroup invariants.** For any
$B\in\operatorname{Rep}_R(G/N)$ and $A\in\operatorname{Rep}_R(G)$,
$\operatorname{Hom}_G(q^*B,A)\cong\operatorname{Hom}_{G/N}(B,A^N)$.
The unit and counit are the original vector and fixed-point inclusion.

Source: derived here. -/
def normalInvariantsAdjunction :
    (resFunctor (QuotientGroup.mk' N) : Rep.{w} R (G ⧸ N) ⥤ Rep.{w} R G) ⊣
      quotientToInvariantsFunctor R N where
  unit := normalInvariantsUnit N
  counit := normalInvariantsCounit N
  left_triangle_components B := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro b
    rfl
  right_triangle_components A := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

/-- **The unit preserves each original vector.** For $b\in B$,
the underlying coefficient of $\eta_B(b)\in(q^*B)^N$ is exactly $b$.

Source: derived here. -/
@[simp] lemma normalInvariantsUnit_apply (B : Rep.{w} R (G ⧸ N)) (b : B) :
    (((normalInvariantsUnit N).app B).hom b).val = b := rfl

/-- **The counit preserves each fixed vector.** For $a\in A^N$,
$\epsilon_A(a)=a\in A$ on the original coefficient module.

Source: derived here. -/
@[simp] lemma normalInvariantsCounit_apply (A : Rep.{w} R G)
    (a : (quotientToInvariantsFunctor R N).obj A) :
    ((normalInvariantsCounit N).app A).hom a = a.val := rfl

/-- **The adjunct has the original coefficient value.** If
$f:q^*B\to A$, then its adjunct $\widehat f:B\to A^N$ satisfies
$\widehat f(b)=f(b)$ after the fixed-point inclusion.

Source: derived here. -/
@[simp] lemma normalInvariantsAdjunction_homEquiv_apply
    (B : Rep.{w} R (G ⧸ N)) (A : Rep.{w} R G)
    (f : (resFunctor (QuotientGroup.mk' N)).obj B ⟶ A) (b : B) :
    (((normalInvariantsAdjunction N).homEquiv B A f).hom b).val = f.hom b := rfl

/-- **The inverse adjunct is the original inclusion.** If
$f:B\to A^N$, its inverse adjunct $q^*B\to A$ sends $b$ to the underlying
vector of $f(b)$.

Source: derived here. -/
@[simp] lemma normalInvariantsAdjunction_homEquiv_symm_apply
    (B : Rep.{w} R (G ⧸ N)) (A : Rep.{w} R G)
    (f : B ⟶ (quotientToInvariantsFunctor R N).obj A) (b : B) :
    (((normalInvariantsAdjunction N).homEquiv B A).symm f).hom b = (f.hom b).val := rfl

/-- **Every inflated-source map factors through the actual fixed points.** For
$f:q^*B\to A$, inflation of its adjunct followed by $\epsilon_A$ equals $f$:
$q^*(\widehat f)\,;\,\epsilon_A=f$.

Source: derived here. -/
lemma normalInvariantsAdjunction_factor
    (B : Rep.{w} R (G ⧸ N)) (A : Rep.{w} R G)
    (f : (resFunctor (QuotientGroup.mk' N)).obj B ⟶ A) :
    (resFunctor (QuotientGroup.mk' N)).map
        ((normalInvariantsAdjunction N).homEquiv B A f) ≫
      (normalInvariantsCounit N).app A = f :=
  ((normalInvariantsAdjunction N).homEquiv B A).symm_apply_apply f

/-- **The fixed-point factorization is unique.** If $g:B\to A^N$ and
$q^*(g)\,;\,\epsilon_A=f$, then $g=\widehat f$ for the inflation adjunction.

Source: derived here. -/
lemma normalInvariantsAdjunction_factor_unique
    (B : Rep.{w} R (G ⧸ N)) (A : Rep.{w} R G)
    (f : (resFunctor (QuotientGroup.mk' N)).obj B ⟶ A)
    (g : B ⟶ (quotientToInvariantsFunctor R N).obj A)
    (h : (resFunctor (QuotientGroup.mk' N)).map g ≫
      (normalInvariantsCounit N).app A = f) :
    g = (normalInvariantsAdjunction N).homEquiv B A f := by
  apply ((normalInvariantsAdjunction N).homEquiv B A).symm.injective
  exact h.trans (normalInvariantsAdjunction_factor N B A f).symm

/-- **Normal-subgroup invariants are a right adjoint.** For arbitrary $G$ and
$N\trianglelefteq G$, the functor $(-)^N$ is right adjoint to quotient inflation.

Source: derived here. -/
instance normalInvariants_isRightAdjoint :
    (quotientToInvariantsFunctor R N : Rep.{w} R G ⥤ Rep.{w} R (G ⧸ N)).IsRightAdjoint :=
  (normalInvariantsAdjunction N).isRightAdjoint

/-- **Normal-subgroup invariants are additive.** For coefficient maps $f,g$,
$(f+g)^N=f^N+g^N$, as follows from the additive inflation adjunction.

Source: derived here. -/
instance normalInvariants_additive :
    (quotientToInvariantsFunctor R N : Rep.{w} R G ⥤ Rep.{w} R (G ⧸ N)).Additive :=
  (normalInvariantsAdjunction N).right_adjoint_additive

/-- **Normal-subgroup invariants are linear over the coefficient ring.** For
$r\in R$ and a coefficient map $f$, $(rf)^N=r(f^N)$ on the actual fixed points.

Source: derived here. -/
instance normalInvariants_linear :
    (quotientToInvariantsFunctor R N : Rep.{w} R G ⥤ Rep.{w} R (G ⧸ N)).Linear R where
  map_smul {A B} r f := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

end

end Rep
