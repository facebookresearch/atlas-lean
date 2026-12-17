/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Rep.InvariantsRingGlobalAdjunction
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Exact underlying-module evaluation of trivial representations

For any ring $R$, the existing trivial-representation functor followed by
underlying-module evaluation is naturally the identity. The exact evaluation
functor reflects limits and colimits, so trivial representations preserve both.
Their actual global-invariants right adjoint therefore preserves injective objects.

Source: derived here.
-/

@[expose] public section

universe w u v

namespace Rep

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {R : Type u} [Ring R] {G : Type v} [Group G]

/-- **Evaluating a trivial representation gives its original module.** The
identity vector maps give a natural isomorphism
$V_{\mathrm{triv}}\,;\,\operatorname{forget}_R\cong V$ of module functors.

Source: derived here. -/
def trivialRingUnderlyingIso :
    (trivialFunctor R G : ModuleCat.{w} R ⥤ Rep.{w} R G) ⋙
      forget₂ (Rep.{w} R G) (ModuleCat.{w} R) ≅ 𝟭 (ModuleCat.{w} R) :=
  NatIso.ofComponents (fun V => {
    hom := ModuleCat.ofHom LinearMap.id
    inv := ModuleCat.ofHom LinearMap.id
    hom_inv_id := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      rfl
    inv_hom_id := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      rfl }) (by
    intro V W f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    rfl)

/-- **Trivial representations preserve the original module limits.** The
identity evaluation isomorphism and reflection by underlying-module evaluation
show that $V\mapsto V_{\mathrm{triv}}$ preserves all limits in its universe.

Source: derived here. -/
instance trivialRing_preservesLimits :
    PreservesLimits (trivialFunctor R G : ModuleCat.{w} R ⥤ Rep.{w} R G) := by
  letI : PreservesLimitsOfSize.{w, w}
      ((trivialFunctor R G : ModuleCat.{w} R ⥤ Rep.{w} R G) ⋙
        forget₂ (Rep.{w} R G) (ModuleCat.{w} R)) :=
    preservesLimits_of_natIso (trivialRingUnderlyingIso (R := R) (G := G)).symm
  exact preservesLimits_of_reflects_of_preserves _
    (forget₂ (Rep.{w} R G) (ModuleCat.{w} R))

/-- **Trivial representations preserve the original module colimits.** The
same identity evaluation and colimit reflection give
$L(\operatorname{colim}X)\cong\operatorname{colim}(LX)$ for every given
module-diagram colimit, where $L(V)=V_{\mathrm{triv}}$.

Source: derived here. -/
instance trivialRing_preservesColimits :
    PreservesColimits (trivialFunctor R G : ModuleCat.{w} R ⥤ Rep.{w} R G) := by
  letI : PreservesColimitsOfSize.{w, w}
      ((trivialFunctor R G : ModuleCat.{w} R ⥤ Rep.{w} R G) ⋙
        forget₂ (Rep.{w} R G) (ModuleCat.{w} R)) :=
    preservesColimits_of_natIso (trivialRingUnderlyingIso (R := R) (G := G)).symm
  exact preservesColimits_of_reflects_of_preserves _
    (forget₂ (Rep.{w} R G) (ModuleCat.{w} R))

/-- **Trivial representations preserve actual short exact module sequences.**
For $0\to V\to W\to Z\to0$ with its original maps, equipping every term
with the trivial $G$-action gives the same short exact sequence in representations.

Source: derived here. -/
lemma trivialRing_map_shortExact (S : ShortComplex (ModuleCat.{w} R))
    (hS : S.ShortExact) : (S.map (trivialFunctor R G)).ShortExact :=
  hS.map_of_exact (trivialFunctor R G)

/-- **Trivial representations preserve original monomorphisms.** If
$f:V\to W$ is monomorphic, its trivial-action map is monomorphic by the
same original injective linear map on coefficient vectors.

Source: derived here. -/
instance trivialRing_preservesMonomorphisms :
    (trivialFunctor R G : ModuleCat.{w} R ⥤ Rep.{w} R G).PreservesMonomorphisms where
  preserves {V W} f :=
    (Rep.mono_iff_injective _).2 ((ModuleCat.mono_iff_injective f).1 inferInstance)

/-- **Global Ring invariants preserve injective representations.** The
actual trivial/global-invariants adjunction has an exact, monomorphism-preserving
left adjoint, so it sends an injective $G$-representation to an injective $R$-module.

Source: derived here. -/
instance globalInvariantsRing_preservesInjectiveObjects :
    (invariantsRingFunctor R G : Rep.{w} R G ⥤ ModuleCat.{w} R).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    globalInvariantsRingAdjunction

end

end Rep
