/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DiamondRelationKernelPair

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry PerfectoidSliceSites PerfectoidDiamondModels AffinePerfectoidVSite

universe w

-- The relation supplies joint monicity; callers need no separate instance on the product map.
example {C : Type*} [Category* C] (J : GrothendieckTopology C) [HasSheafify J (Type w)]
    {R X : Sheaf J (Type w)} (f g : R ⟶ X) (e : EquivalenceRelation f g) :
    IsPullback f g (coequalizer.π f g) (coequalizer.π f g) :=
  DiamondRelationKernelPair.sheafKernel J f g e

-- Two quotient-equal maps admit a unique lifting to the original relation, not just some sheaf.
example (p : ℕ) [Fact p.Prime] (R : Relation p) (T : VSheaf p) (a b : T ⟶ R.X.sheaf)
    (h : a ≫ quotientAtlas p R = b ≫ quotientAtlas p R) :
    ∃! t : T ⟶ R.R.sheaf, t ≫ R.source = a ∧ t ≫ R.target = b := by
  let := WantedExt.AlgebraicGeometry.AnalyticDiamondification.relationToKernelIsIso p R
  let t := pullback.lift a b h ≫ inv (relationToKernel p R)
  have ht : t ≫ relationToKernel p R = pullback.lift a b h := by simp [t]
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · rw [← relationToKernel_fst p R, ← Category.assoc, ht, pullback.lift_fst]
  · rw [← relationToKernel_snd p R, ← Category.assoc, ht, pullback.lift_snd]
  · rintro u ⟨ha, hb⟩
    apply (cancel_mono (relationToKernel p R)).1
    rw [ht]
    apply pullback.hom_ext
    · simpa only [Category.assoc, relationToKernel_fst, pullback.lift_fst] using ha
    · simpa only [Category.assoc, relationToKernel_snd, pullback.lift_snd] using hb
