/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Rep.NormalInvariantsAdjunction

/-!
# Normal invariants and change of groups

Let $\phi:H\to G$ be a group homomorphism, $M\trianglelefteq H$,
$N\trianglelefteq G$, and $\phi(M)\subseteq N$. The quotient homomorphism
$\bar\phi:H/M\to G/N$ and the original vector inclusion give
$\bar\phi^*(A^N)\to(\phi^*A)^M$. These maps are natural in the representation
$A$, are monomorphic, and have identity and composition laws on the actual
coefficient maps. No finiteness or surjectivity of $\phi$ is needed.

Source: derived here.
-/

@[expose] public section

universe w u v v' v''

namespace Rep

open CategoryTheory

noncomputable section

variable {R : Type u} [CommRing R]
variable {G : Type v} [Group G] {H : Type v'} [Group H]
variable (φ : H →* G) (M : Subgroup H) [M.Normal] (N : Subgroup G) [N.Normal]
variable (hMN : M ≤ N.comap φ)

/-- **Restriction sends normal-fixed vectors to normal-fixed vectors.** Under
$\phi(M)\subseteq N$, the original inclusion gives a natural map
$\bar\phi^*(A^N)\to(\phi^*A)^M$ of $H/M$-representations.

Source: derived here. -/
def normalInvariantsGroupComparison :
    (quotientToInvariantsFunctor R N : Rep.{w} R G ⥤ Rep.{w} R (G ⧸ N)) ⋙
        resFunctor (QuotientGroup.map M N φ hMN) ⟶
      resFunctor φ ⋙ quotientToInvariantsFunctor R M where
  app A := ofHom ⟨(Representation.invariants (A.ρ.comp N.subtype)).subtype.codRestrict
    (Representation.invariants (((resFunctor φ).obj A).ρ.comp M.subtype)) (by
      intro a m
      exact a.property ⟨φ m.val, hMN m.property⟩), fun g => by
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

/-- **The group comparison preserves the original coefficient vector.** For
$a\in A^N$, its image in $(\phi^*A)^M$ has original coefficient $a$.

Source: derived here. -/
@[simp] lemma normalInvariantsGroupComparison_apply (A : Rep.{w} R G)
    (a : (quotientToInvariantsFunctor R N).obj A) :
    (((normalInvariantsGroupComparison φ M N hMN).app A).hom a).val = a.val := rfl

/-- **Normal-fixed restriction comparison is monomorphic.** For any
$A\in\operatorname{Rep}_R(G)$ and $\phi(M)\subseteq N$, the map
$\bar\phi^*(A^N)\to(\phi^*A)^M$ is injective on the actual coefficient module.

Source: derived here. -/
instance normalInvariantsGroupComparison_mono (A : Rep.{w} R G) :
    Mono ((normalInvariantsGroupComparison φ M N hMN).app A) :=
  (Rep.mono_iff_injective _).2 (by
    intro a b h
    apply Subtype.ext
    exact congrArg Subtype.val h)

/-- **Coefficient maps commute with normal-fixed restriction.** For $f:A\to B$,
the original comparison square satisfies
$\bar\phi^*(f^N)\,;\,c_B=c_A\,;\,(\phi^*f)^M$.

Source: derived here. -/
lemma normalInvariantsGroupComparison_naturality
    {A B : Rep.{w} R G} (f : A ⟶ B) :
    (resFunctor (QuotientGroup.map M N φ hMN)).map
        ((quotientToInvariantsFunctor R N).map f) ≫
      (normalInvariantsGroupComparison φ M N hMN).app B =
        (normalInvariantsGroupComparison φ M N hMN).app A ≫
          (quotientToInvariantsFunctor R M).map ((resFunctor φ).map f) :=
  (normalInvariantsGroupComparison φ M N hMN).naturality f

/-- **The first comparison route reads the original coefficient map.** In the
restriction square for $f:A\to B$, a vector $a\in A^N$ has original image
$f(a)$ along the route that first applies $f^N$.

Source: derived here. -/
lemma normalInvariantsGroupComparison_first_route
    {A B : Rep.{w} R G} (f : A ⟶ B)
    (a : (quotientToInvariantsFunctor R N).obj A) :
    (((normalInvariantsGroupComparison φ M N hMN).app B).hom
      (((resFunctor (QuotientGroup.map M N φ hMN)).map
        ((quotientToInvariantsFunctor R N).map f)).hom a)).val = f.hom a.val := rfl

/-- **The second comparison route reads the original coefficient map.** In the
same square, a vector $a\in A^N$ has original image $f(a)$ along the route that
first changes the normal-fixed witness.

Source: derived here. -/
lemma normalInvariantsGroupComparison_second_route
    {A B : Rep.{w} R G} (f : A ⟶ B)
    (a : (quotientToInvariantsFunctor R N).obj A) :
    (((quotientToInvariantsFunctor R M).map ((resFunctor φ).map f)).hom
      (((normalInvariantsGroupComparison φ M N hMN).app A).hom a)).val =
        f.hom a.val := rfl

variable {K : Type v''} [Group K]
variable (ψ : K →* H) (L : Subgroup K) [L.Normal] (hLM : L ≤ M.comap ψ)

/-- **Two group restrictions give the same normal-fixed coefficient map.**
For $\psi:K\to H$ with $\psi(L)\subseteq M$, the route using $c_\phi$ and
$c_\psi$ equals $c_{\phi\psi}$ on the underlying $R$-linear maps from $A^N$
to $((\phi\psi)^*A)^L$. The quotient actions use the original quotient maps.

Source: derived here. -/
lemma normalInvariantsGroupComparison_comp_linear (A : Rep.{w} R G) :
    (((resFunctor (QuotientGroup.map L M ψ hLM)).map
        ((normalInvariantsGroupComparison φ M N hMN).app A) ≫
      (normalInvariantsGroupComparison ψ L M hLM).app
        ((resFunctor φ).obj A)).hom.toLinearMap) =
      ((normalInvariantsGroupComparison (φ.comp ψ) L N
        (fun x hx => hMN (hLM hx))).app A).hom.toLinearMap := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  rfl

/-- **Identity restriction has the identity normal-fixed coefficient map.**
For $\phi=\operatorname{id}_G$ and $M=N$, the comparison acts as the identity
$R$-linear map on the actual submodule $A^N$.

Source: derived here. -/
lemma normalInvariantsGroupComparison_id_linear (A : Rep.{w} R G) :
    ((normalInvariantsGroupComparison (MonoidHom.id G) N N le_rfl).app A).hom.toLinearMap =
      (LinearMap.id : (quotientToInvariantsFunctor R N).obj A →ₗ[R]
        (quotientToInvariantsFunctor R N).obj A) := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  rfl

end

end Rep
