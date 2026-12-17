/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Rep.InvariantsRingFunctor
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Inflation, successive fixed points and injectives over arbitrary rings

Let $R$ be a ring and $N\trianglelefteq G$. Inflation along $G\to G/N$ is
left adjoint to the actual kernel-intersection normal-invariants functor.
Its unit and counit preserve the original coefficient vectors. The same
vectors give $(A^N)^{G/N}\cong A^G$, naturally in $A$. Exactness of inflation
then shows that the normal-invariants functor preserves injective objects.

Source: derived here.
-/

@[expose] public section

universe w u v

namespace Rep

open CategoryTheory Representation

noncomputable section

variable {R : Type u} [Ring R] {G : Type v} [Group G]
variable (N : Subgroup G) [N.Normal]

/-- **The Ring inflation unit keeps the original quotient vector.** For
$B\in\operatorname{Rep}_R(G/N)$, every vector of $q^*B$ is fixed by $N$,
giving $\eta_B:B\to(q^*B)^N$, $b\mapsto b$, naturally in $B$.

Source: derived here. -/
def normalInvariantsRingUnit :
    𝟭 (Rep.{w} R (G ⧸ N)) ⟶
      resFunctor (QuotientGroup.mk' N) ⋙ normalInvariantsRingFunctor R N where
  app B := ofHom ⟨(LinearMap.id : B →ₗ[R] B).codRestrict
    (invariantsRing (((resFunctor (QuotientGroup.mk' N)).obj B).ρ.comp N.subtype)) (by
      intro b
      apply (mem_invariantsRing _ _).2
      intro n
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
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

/-- **The Ring inflation counit is the original fixed-point inclusion.** For
$A\in\operatorname{Rep}_R(G)$, $\epsilon_A:q^*(A^N)\to A$ is the inclusion
of the actual kernel-intersection submodule, natural in coefficient maps.

Source: derived here. -/
def normalInvariantsRingCounit :
    normalInvariantsRingFunctor R N ⋙ resFunctor (QuotientGroup.mk' N) ⟶
      𝟭 (Rep.{w} R G) where
  app A := ofHom (quotientToInvariantsRing_lift A.ρ N)
  naturality {A B} f := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    rfl

/-- **Inflation is left adjoint to actual normal invariants over any ring.**
For the original $R$-representations,
$\operatorname{Hom}_G(q^*B,A)\cong\operatorname{Hom}_{G/N}(B,A^N)$,
with unit and counit given by the same coefficient vectors and inclusion.

Source: derived here. -/
def normalInvariantsRingAdjunction :
    (resFunctor (QuotientGroup.mk' N) : Rep.{w} R (G ⧸ N) ⥤ Rep.{w} R G) ⊣
      normalInvariantsRingFunctor R N where
  unit := normalInvariantsRingUnit N
  counit := normalInvariantsRingCounit N
  left_triangle_components B := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro b
    rfl
  right_triangle_components A := by
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl

/-- **Normal Ring invariants are a right adjoint.** For arbitrary $R,G,N$,
the kernel-intersection normal-invariants functor is right adjoint to inflation.

Source: derived here. -/
instance normalInvariantsRing_isRightAdjoint :
    (normalInvariantsRingFunctor R N : Rep.{w} R G ⥤ Rep.{w} R (G ⧸ N)).IsRightAdjoint :=
  (normalInvariantsRingAdjunction N).isRightAdjoint

/-- **The Ring adjunct reads the original coefficient map.** If $f:q^*B\to A$,
then the original vector underlying its adjunct at $b$ is $f(b)$.

Source: derived here. -/
@[simp] lemma normalInvariantsRing_homEquiv_val (B : Rep.{w} R (G ⧸ N))
    (A : Rep.{w} R G) (f : (resFunctor (QuotientGroup.mk' N)).obj B ⟶ A) (b : B) :
    (((normalInvariantsRingAdjunction N).homEquiv B A f).hom b).val = f.hom b := rfl

/-- **The Ring counit reads the original fixed vector.** For $a\in A^N$,
the original coefficient of $\epsilon_A(a)$ is the vector $a$ itself.

Source: derived here. -/
@[simp] lemma normalInvariantsRingCounit_val (A : Rep.{w} R G)
    (a : (normalInvariantsRingFunctor R N).obj A) :
    ((normalInvariantsRingCounit N).app A).hom a = a.val := rfl

/-- **Successive fixed points have the same original vector over any ring.**
The map $(A^N)^{G/N}\to A^G$ forgets the two kernel-intersection witnesses.
Its inverse equips a $G$-fixed vector with both witnesses, giving an $R$-linear equivalence.

Source: derived here. -/
def normalInvariantsRingEquiv (A : Rep.{w} R G) :
    invariantsRing ((normalInvariantsRingFunctor R N).obj A).ρ ≃ₗ[R]
      invariantsRing A.ρ where
  toFun a := ⟨a.val.val, (mem_invariantsRing _ _).2 (fun g =>
    congrArg Subtype.val ((mem_invariantsRing _ a.val).1 a.property (g : G ⧸ N)))⟩
  invFun a := ⟨⟨a.val, (mem_invariantsRing _ _).2
    (fun n => (mem_invariantsRing _ a.val).1 a.property n.val)⟩, by
      apply (mem_invariantsRing _ _).2
      intro g
      refine QuotientGroup.induction_on g ?_
      intro g
      apply Subtype.ext
      exact (mem_invariantsRing _ a.val).1 a.property g⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv a := by
    apply Subtype.ext
    rfl
  map_add' a b := by
    apply Subtype.ext
    rfl
  map_smul' r a := by
    apply Subtype.ext
    rfl

/-- **Normal and quotient Ring invariants compose naturally.** The actual
original-vector equivalences give $(-)^N\,;\,(-)^{G/N}\cong(-)^G$
as functors from $\operatorname{Rep}_R(G)$ to $R$-modules.

Source: derived here. -/
def normalInvariantsRingCompositionIso :
    (normalInvariantsRingFunctor R N : Rep.{w} R G ⥤ Rep.{w} R (G ⧸ N)) ⋙
      invariantsRingFunctor R (G ⧸ N) ≅ invariantsRingFunctor R G :=
  NatIso.ofComponents (fun A => (normalInvariantsRingEquiv N A).toModuleIso) (by
    intro A B f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl)

/-- **Normal invariants preserve injective representations over any ring.**
The exact inflation functor preserves monomorphisms, so its actual Ring
right adjoint sends an injective $G$-representation to an injective $G/N$-representation.

Source: derived here. -/
instance normalInvariantsRing_preservesInjectiveObjects :
    (normalInvariantsRingFunctor R N :
      Rep.{w} R G ⥤ Rep.{w} R (G ⧸ N)).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (normalInvariantsRingAdjunction N)

end

end Rep
