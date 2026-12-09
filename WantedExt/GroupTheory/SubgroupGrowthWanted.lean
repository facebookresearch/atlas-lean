/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GroupTheory.GroupGrowthGenerators
public import MathlibExt.GroupTheory.GrowthComparison

@[expose] public section

namespace MathlibExt.GroupTheory.SubgroupGrowthWanted

noncomputable def growthFunction {G ι : Type*} [Group G] [Finite ι]
    (S : Group.Generators G ι) : GrowthComparison.GrowthFunction :=
  GrowthComparison.ofNatCeil ⟨S.growth, by
    intro m n hmn
    have := S.finite_wordLength_le n
    exact Nat.card_le_card_of_injective
      (fun g : {g : G // S.wordLength g ≤ m} =>
        (⟨g.1, g.2.trans hmn⟩ : {g : G // S.wordLength g ≤ n}))
      (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))⟩

/-- **A finitely generated subgroup grows no faster than the group.** Let `S` be a finite
generating family of a group `G`, and let `T` be a finite generating family of a subgroup
`H ≤ G`. Then the growth function of `H` with respect to `T` is quasi-dominated by that
of `G` with respect to `S`. These finite generating families imply that both groups are
finitely generated. Growth at a nonnegative real radius `r` is evaluated at `⌈r⌉₊`.

Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg lecture notes,
summer semester 2022, version of July 29, 2022, Proposition 5.2.11:
<https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf>. -/
theorem_wanted growth_quasiDominated_of_subgroup {G ι κ : Type*} [Group G]
    [Finite ι] [Finite κ] (S : Group.Generators G ι) (H : Subgroup G)
    (T : Group.Generators H κ) :
    GrowthComparison.QuasiDominated (growthFunction T) (growthFunction S)

end MathlibExt.GroupTheory.SubgroupGrowthWanted
