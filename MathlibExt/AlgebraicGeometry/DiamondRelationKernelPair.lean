/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidSliceSites
import MathlibExt.CategoryTheory.Sites.EquivalenceRelation

/-!
# The kernel pair of a diamond presentation

The two projections of a representable pro-étale equivalence relation identify it with the kernel
pair of its quotient map in v-sheaves. The comparison is the pullback lift of those projections.

Reference: P. Scholze, *Étale cohomology of diamonds*, Proposition 11.3(ii).
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidSliceSites

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open PerfectoidDiamondModels AffinePerfectoidVSite

/-- Let $p$ be a prime and $R \rightrightarrows X$ a representable pro-étale equivalence relation of
perfectoid spaces (`Relation p`), with quotient v-sheaf $X/R$, the coequalizer. Then the canonical
map from $R$ to the kernel pair $X \times_{X/R} X$ of the quotient map is an isomorphism. -/
theorem relationToKernelIsIso (p : ℕ) [Fact p.Prime] (R : Relation p) :
    IsIso (relationToKernel p R) := by
  obtain ⟨r, hr₁, hr₂⟩ := R.reflexivity
  obtain ⟨s, hs₁, hs₂⟩ := R.symmetry
  obtain ⟨t, ht₁, ht₂⟩ := R.transitivity
  let : Mono (prod.lift R.source R.target) := R.mono
  let e : EquivalenceRelation R.source R.target :=
    { right_cancellation := fun {_} a b h₁ h₂ ↦ (cancel_mono (prod.lift R.source R.target)).1
        (by simp only [prod.comp_lift, h₁, h₂])
      r := r, reflexivity₁ := hr₁, reflexivity₂ := hr₂
      s := s, symmetry₁ := hs₁, symmetry₂ := hs₂
      c := pullback.cone R.target R.source
      isLimit := pullback.isLimit R.target R.source
      t := t, transitivity₁ := ht₁, transitivity₂ := ht₂ }
  have h := Sheaf.isKernelPair_coequalizer_π (topology p) R.source R.target e
  have eq : relationToKernel p R = h.isoPullback.hom := by
    apply pullback.hom_ext
    · exact (relationToKernel_fst p R).trans h.isoPullback_hom_fst.symm
    · exact (relationToKernel_snd p R).trans h.isoPullback_hom_snd.symm
  exact eq.symm ▸ (h.isoPullback.isIso_hom)

end MathlibExt.AlgebraicGeometry.PerfectoidSliceSites
