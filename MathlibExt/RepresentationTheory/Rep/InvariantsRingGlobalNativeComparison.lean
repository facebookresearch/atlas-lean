/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Rep.InvariantsRingGlobalAdjunction
public import MathlibExt.RepresentationTheory.Rep.InvariantsRingNativeComparison

/-!
# The Ring global adjunction specializes to the existing commutative adjunction

For commutative $R$, the proved original-vector comparison between Ring and
existing global invariants commutes with the trivial-representation unit,
fixed-point counit and hom adjunction. Native transport through that comparison
therefore gives exactly the existing global-invariants adjunction.

Source: derived here.
-/

@[expose] public section

universe w u v

namespace Rep

open CategoryTheory

noncomputable section

variable {R : Type u} [CommRing R] {G : Type v} [Group G]

/-- **Global specialization preserves the original trivial-action unit.**
For every $V$, the Ring unit followed by original-vector specialization equals
the existing unit $V\to(V_{\mathrm{triv}})^G$.

Source: derived here. -/
lemma globalInvariantsRing_unit_native_compare (V : ModuleCat.{w} R) :
    (globalInvariantsRingUnit (R := R) (G := G)).app V ≫
      ((invariantsRingFunctorNativeIso (R := R) (G := G)).app
        ((trivialFunctor R G).obj V)).hom =
      (invariantsAdjunction R G).unit.app V := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rfl

/-- **Global specialization preserves the original invariant inclusion.**
For every $A$, trivializing the specialization followed by the existing counit
equals the Ring counit $(A^G)_{\mathrm{triv}}\to A$.

Source: derived here. -/
lemma globalInvariantsRing_counit_native_compare (A : Rep.{w} R G) :
    (trivialFunctor R G).map
        ((invariantsRingFunctorNativeIso (R := R) (G := G)).app A).hom ≫
      (invariantsAdjunction R G).counit.app A =
        (globalInvariantsRingCounit (R := R) (G := G)).app A := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro a
  rfl

/-- **Global specialization preserves every original hom adjunct.**
For $f:V_{\mathrm{triv}}\to A$, the Ring adjunct followed by specialization
equals the existing invariant-valued adjunct, retaining the coefficient $f(v)$.

Source: derived here. -/
lemma globalInvariantsRing_homEquiv_native_compare (V : ModuleCat.{w} R)
    (A : Rep.{w} R G) (f : (trivialFunctor R G).obj V ⟶ A) :
    globalInvariantsRingAdjunction.homEquiv V A f ≫
      ((invariantsRingFunctorNativeIso (R := R) (G := G)).app A).hom =
        (invariantsAdjunction R G).homEquiv V A f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rfl

/-- **Native right-adjoint transport gives the existing global adjunction.**
Transporting the Ring adjunction through the proved original-vector natural
isomorphism $\theta:(-)^G_{\mathrm{Ring}}\cong(-)^G_{\mathrm{existing}}$ yields
exactly the existing trivial/global-invariants adjunction.

Source: derived here. -/
lemma globalInvariantsRingAdjunction_native_transport :
    (globalInvariantsRingAdjunction (R := R) (G := G)).ofNatIsoRight
        (invariantsRingFunctorNativeIso :
          (invariantsRingFunctor R G : Rep.{w} R G ⥤ ModuleCat.{w} R) ≅
            invariantsFunctor R G) = invariantsAdjunction R G := by
  apply Adjunction.ext
  apply NatTrans.ext'
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rfl

end

end Rep
