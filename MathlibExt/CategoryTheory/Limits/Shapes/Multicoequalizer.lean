/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.EffectiveEpi.Coproduct
public import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer

/-!
# Effective families of multicoequalizer legs

For a multispan index `I : MultispanIndex J C` in any category, its multicoequalizer legs
`Multicoequalizer.π I b : I.right b ⟶ multicoequalizer I` form an effective epimorphic
family whenever that multicoequalizer exists. If the particular coproduct of `I.right`
also exists, its map to the multicoequalizer is epic. Neither assertion requires a
coproduct of `I.left`, monic legs, pullbacks or category-wide colimits.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Limits.Multicoequalizer

universe v u w₁ w₂

variable {C : Type u} [Category.{v} C] {J : MultispanShape.{w₁, w₂}}
  (I : MultispanIndex J C) [HasMulticoequalizer I]

/-- In a category `C`, for a multispan index `I : MultispanIndex J C` and
`[HasMulticoequalizer I]`, the legs `π I b : I.right b ⟶ multicoequalizer I` form an
`EffectiveEpiFamily`. A family `e b : I.right b ⟶ W` compatible on every pair with equal
composites through `π I` descends uniquely by `Multicoequalizer.desc I W e`. No coproduct,
pullback or monicity hypothesis is required, and the two index universes are independent. -/
instance effectiveEpiFamily_π : EffectiveEpiFamily I.right (π I) := by
  refine ⟨⟨{ desc := ?_, fac := ?_, uniq := ?_ }⟩⟩
  · intro W e h
    exact Multicoequalizer.desc I W e
      (fun a ↦ h (J.fst a) (J.snd a) (I.fst a) (I.snd a) (condition I a))
  · intro W e h b
    exact π_desc I W e _ b
  · intro W e h m hm
    apply hom_ext I
    intro b
    exact (hm b).trans (π_desc I W e _ b).symm

/-- In a category `C`, given `I : MultispanIndex J C`, `[HasMulticoequalizer I]` and
`[HasCoproduct I.right]`, `Sigma.desc (π I) : ∐ I.right ⟶ multicoequalizer I` is epic.
No coproduct of `I.left` or further colimits are needed. -/
instance epi_sigmaDesc_π [HasCoproduct I.right] : Epi (Sigma.desc (π I)) :=
  inferInstanceAs (Epi (Sigma.desc (π I)))

end CategoryTheory.Limits.Multicoequalizer
