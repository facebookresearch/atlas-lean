/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Rep.NormalInvariantsAdjunction

/-!
# Composition of normal-subgroup and quotient invariants

For a commutative ring $R$, a group $G$ and $N\trianglelefteq G$, the original
vector inclusions give $(A^N)^{G/N}\cong A^G$. The inverse sends a $G$-fixed vector
to the same vector with its two fixed-point witnesses. This comparison is natural
in $A$ and agrees with the composition of the two inflation adjunctions.

Source: derived here.
-/

@[expose] public section

universe w u v

namespace Rep

open CategoryTheory

noncomputable section

variable {R : Type u} [CommRing R] {G : Type v} [Group G]
variable (N : Subgroup G) [N.Normal]

/-- **Successive fixed points are the original group fixed points.** For
$A\in\operatorname{Rep}_R(G)$, the map $(A^N)^{G/N}\to A^G$ forgets the nested
subtype witnesses, and its inverse equips a $G$-fixed vector with both witnesses.
These maps are mutually inverse $R$-linear maps.

Source: derived here. -/
def normalInvariantsEquiv (A : Rep.{w} R G) :
    Representation.invariants ((quotientToInvariantsFunctor R N).obj A).ρ ≃ₗ[R]
      Representation.invariants A.ρ where
  toFun a := ⟨a.val.val, by
    intro g
    exact congrArg Subtype.val (a.property (g : G ⧸ N))⟩
  invFun a := ⟨⟨a.val, fun n => a.property n.val⟩, by
    intro g
    refine QuotientGroup.induction_on g ?_
    intro g
    apply Subtype.ext
    exact a.property g⟩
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

/-- **The fixed-point comparison preserves the coefficient vector.** For
$a\in(A^N)^{G/N}$, the original vector underlying its image in $A^G$ is $a$.

Source: derived here. -/
@[simp] lemma normalInvariantsEquiv_apply_val (A : Rep.{w} R G)
    (a : Representation.invariants ((quotientToInvariantsFunctor R N).obj A).ρ) :
    (normalInvariantsEquiv N A a).val = a.val.val := rfl

/-- **The inverse comparison preserves the coefficient vector.** For
$a\in A^G$, the vector in $A$ underlying its image in $(A^N)^{G/N}$ is $a$.

Source: derived here. -/
@[simp] lemma normalInvariantsEquiv_symm_apply_val (A : Rep.{w} R G)
    (a : Representation.invariants A.ρ) :
    ((normalInvariantsEquiv N A).symm a).val.val = a.val := rfl

/-- **Normal invariants compose naturally with quotient invariants.** The
original vector comparison gives a natural isomorphism of $R$-module functors
$(-)^N\,;\,(-)^{G/N}\cong(-)^G$ on $\operatorname{Rep}_R(G)$.

Source: derived here. -/
def normalInvariantsCompositionIso :
    (quotientToInvariantsFunctor R N : Rep.{w} R G ⥤ Rep.{w} R (G ⧸ N)) ⋙
      invariantsFunctor R (G ⧸ N) ≅
      invariantsFunctor R G :=
  NatIso.ofComponents (fun A => (normalInvariantsEquiv N A).toModuleIso) (by
    intro A B f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    rfl)

/-- **The natural composition isomorphism reads the original vector.** For
$a\in(A^N)^{G/N}$, its image under the component $\theta_A$ has coefficient $a$.

Source: derived here. -/
@[simp] lemma normalInvariantsCompositionIso_hom_apply (A : Rep.{w} R G)
    (a : (invariantsFunctor R (G ⧸ N)).obj
      ((quotientToInvariantsFunctor R N).obj A)) :
    (((normalInvariantsCompositionIso N).app A).hom.hom a).val = a.val.val := rfl

/-- **The inverse natural comparison reads the original vector.** For
$a\in A^G$, the component $\theta_A^{-1}$ has the same original coefficient $a$.

Source: derived here. -/
@[simp] lemma normalInvariantsCompositionIso_inv_apply (A : Rep.{w} R G)
    (a : (invariantsFunctor R G).obj A) :
    ((((normalInvariantsCompositionIso N).app A).inv.hom a).val).val = a.val := rfl

/-- **The group-invariant inclusion agrees with both fixed-point inclusions.**
For $A\in\operatorname{Rep}_R(G)$, the maps from $(A^N)^{G/N}$ to the original
module $A$ satisfy $\theta_A\,;\,\iota_{A^G}=\iota_{A^N}\circ\iota_{(A^N)^{G/N}}$.

Source: derived here. -/
lemma normalInvariantsCompositionIso_hom_inclusion (A : Rep.{w} R G) :
    ((normalInvariantsCompositionIso N).app A).hom ≫
        ModuleCat.ofHom (Representation.invariants A.ρ).subtype =
      ModuleCat.ofHom
        ((Representation.invariants (A.ρ.comp N.subtype)).subtype.comp
          (Representation.invariants
            ((quotientToInvariantsFunctor R N).obj A).ρ).subtype) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rfl

/-- **Inflation preserves the trivial representation.** For every $R$-module
$V$, inflating the trivial $G/N$-action gives the trivial $G$-action, naturally
and by the identity on $V$.

Source: derived here. -/
def normalInflationTrivialIso :
    (trivialFunctor R (G ⧸ N) : ModuleCat.{w} R ⥤ Rep.{w} R (G ⧸ N)) ⋙
      resFunctor (QuotientGroup.mk' N) ≅
      trivialFunctor R G :=
  NatIso.ofComponents (fun V => Iso.refl ((trivialFunctor R G).obj V)) (by
    intro V W f
    rfl)

/-- **The two adjunctions compute the same invariant-valued map.** For
$f:V_{\mathrm{triv}}\to A$, taking its $N$-adjunct, then its $G/N$-invariant
adjunct, and applying $\theta_A$ equals the original $G$-invariant adjunct of $f$.

Source: derived here. -/
lemma normalInvariantsAdjunction_composition (V : ModuleCat.{w} R)
    (A : Rep.{w} R G) (f : (trivialFunctor R G).obj V ⟶ A) :
    (invariantsAdjunction R (G ⧸ N)).homEquiv V
        ((quotientToInvariantsFunctor R N).obj A)
        ((normalInvariantsAdjunction N).homEquiv
          ((trivialFunctor R (G ⧸ N)).obj V) A f) ≫
      ((normalInvariantsCompositionIso N).app A).hom =
        (invariantsAdjunction R G).homEquiv V A f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rfl

/-- **Coefficient maps commute with the original invariant comparison.** For
$f:A\to B$, the two actual module maps from $(A^N)^{G/N}$ to $B^G$ satisfy
$(f^N)^{G/N}\,;\,\theta_B=\theta_A\,;\,f^G$.

Source: derived here. -/
lemma normalInvariantsCompositionIso_naturality
    {A B : Rep.{w} R G} (f : A ⟶ B) :
    (invariantsFunctor R (G ⧸ N)).map
        ((quotientToInvariantsFunctor R N).map f) ≫
      ((normalInvariantsCompositionIso N).app B).hom =
        ((normalInvariantsCompositionIso N).app A).hom ≫
          (invariantsFunctor R G).map f :=
  (normalInvariantsCompositionIso N).hom.naturality f

end

end Rep
