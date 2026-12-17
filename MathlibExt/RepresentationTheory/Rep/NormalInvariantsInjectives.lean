/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Rep.NormalInvariantsAdjunction
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# The exact inflation adjunction and injective normal invariants

For $N\trianglelefteq G$ and a commutative ring $R$, inflation along
$G\to G/N$ preserves all limits and colimits and is fully faithful. Hence the
actual normal-invariants functor $A\mapsto A^N$ sends injective
$G$-representations to injective $G/N$-representations. Its counit is the
monomorphic original fixed-point inclusion. Left exactness applies to the
original short-complex maps, without an assumption of exact invariants.

Source: derived here.
-/

@[expose] public section

universe w u v

namespace Rep

open CategoryTheory Limits

noncomputable section

variable {R : Type u} [CommRing R] {G : Type v} [Group G]
variable (N : Subgroup G) [N.Normal]

/-- **Inflation along a normal quotient is fully faithful.** Since
$q:G\to G/N$ is surjective, an $R$-linear map intertwines the inflated actions
exactly when it intertwines the original quotient actions.

Source: derived here. -/
instance normalInflation_full :
    (resFunctor.{w} (k := R) (QuotientGroup.mk' N)).Full :=
  full_res _ (QuotientGroup.mk'_surjective N)

/-- **Every quotient representation is recovered by the inflation unit.** The
natural unit $\eta_B:B\to(q^*B)^N$ is an isomorphism for every
$B\in\operatorname{Rep}_R(G/N)$, by full faithfulness of inflation.

Source: derived here. -/
instance normalInvariantsUnit_isIso : IsIso (normalInvariantsUnit.{w} (R := R) N) :=
  inferInstanceAs (IsIso (normalInvariantsAdjunction.{w} (R := R) N).unit)

/-- **Inflation followed by normal invariants has its canonical unit inverse.**
The actual unit gives $\operatorname{Id}\cong q^*\,;\,(-)^N$ on
$\operatorname{Rep}_R(G/N)$; its forward map is the original vector inclusion.

Source: derived here. -/
def normalInflationUnitIso :
    𝟭 (Rep.{w} R (G ⧸ N)) ≅
      resFunctor (QuotientGroup.mk' N) ⋙ quotientToInvariantsFunctor R N :=
  asIso (normalInvariantsUnit N)

/-- **The counit is always monomorphic.** For every $G$-representation $A$,
$\epsilon_A:q^*(A^N)\to A$ is the actual submodule inclusion and is injective
on its underlying coefficient vectors.

Source: derived here. -/
instance normalInvariantsCounit_mono (A : Rep.{w} R G) :
    Mono ((normalInvariantsCounit N).app A) :=
  (Rep.mono_iff_injective _).2 (by
    intro a b h
    exact Subtype.ext h)

/-- **Normal invariants preserve injective representations.** Inflation is
exact and in particular preserves monomorphisms. Its actual right adjoint
therefore sends an injective $G$-representation $I$ to an injective
$G/N$-representation $I^N$.

Source: derived here. -/
instance normalInvariants_preservesInjectiveObjects :
    (quotientToInvariantsFunctor R N :
      Rep.{w} R G ⥤ Rep.{w} R (G ⧸ N)).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (normalInvariantsAdjunction N)

/-- **The original fixed points of an injective object are injective.** If
$I\in\operatorname{Rep}_R(G)$ is injective, its quotient-action object $I^N$
is injective in $\operatorname{Rep}_R(G/N)$.

Source: derived here. -/
lemma normalInvariants_injective (I : Rep.{w} R G) [Injective I] :
    Injective ((quotientToInvariantsFunctor R N).obj I) := inferInstance

/-- **Normal invariants preserve the left-exact original maps.** Let
$K\xrightarrow{i}M\xrightarrow{p}A$ be exact in $\operatorname{Rep}_R(G)$,
with $i$ monomorphic. Then $K^N\xrightarrow{i^N}M^N\xrightarrow{p^N}A^N$ is
exact at $M^N$. Only left exactness of the inflation right adjoint is used.

Source: derived here. -/
lemma normalInvariants_leftExact (S : ShortComplex (Rep.{w} R G))
    (hS : S.Exact) [Mono S.f] :
    (S.map (quotientToInvariantsFunctor R N)).Exact :=
  hS.map_of_mono_of_preservesKernel (quotientToInvariantsFunctor R N)
    inferInstance inferInstance

/-- **The actual unit followed by its inverse fixes every vector.** For
$B\in\operatorname{Rep}_R(G/N)$ and $b\in B$, the inverse of the canonical
unit sends $\eta_B(b)$ back to $b$.

Source: derived here. -/
lemma normalInflationUnitIso_inv_unit_apply (B : Rep.{w} R (G ⧸ N)) (b : B) :
    (((normalInflationUnitIso N).app B).inv.hom
      (((normalInflationUnitIso N).app B).hom.hom b)) = b := by
  have h := congrArg (fun f : B ⟶ B => f.hom b)
    ((normalInflationUnitIso N).app B).hom_inv_id
  exact h

end

end Rep
