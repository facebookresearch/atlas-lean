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
public import WantedExt.GroupTheory.JustInfiniteIntermediateGrowthBranchKourovka15Problem17Wanted

@[expose] public section

namespace MathlibExt.GroupTheory.ExponentialGrowthRateWanted

open MathlibExt.GroupTheory.JustInfiniteIntermediateGrowthBranchKourovka15Problem17Wanted

noncomputable def growthOrderHom {G : Type*} [Group G] {k : ℕ}
    (P : Group.Generators G (Fin k)) : ℕ →o ℕ where
  toFun := P.growth
  monotone' := by
    intro m n hmn
    have := P.finite_wordLength_le n
    exact Nat.card_le_card_of_injective
      (fun g : {g : G // P.wordLength g ≤ m} =>
        (⟨g.1, g.2.trans hmn⟩ : {g : G // P.wordLength g ≤ n}))
      (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))

noncomputable def exponentialGrowth : GrowthComparison.GrowthFunction :=
  ⟨⟨fun r => ⟨Real.exp (r : ℝ), (Real.exp_pos _).le⟩,
    fun _ _ h => Real.exp_le_exp.mpr h⟩⟩

/-- **Growth rate and exponential growth type.** Let `G` be a group with a finite generating
family `P` indexed by `Fin k`, and let `β(n) = P.growth n` count its closed word ball of
natural radius `n`. The real root sequence `β(n) ^ (1 / n)` converges along natural numbers
to `ρ = growthRate P`, and `ρ` is its infimum over `n ≥ 1`. The exponent uses real division
(so its value at `n = 0` is zero); radius zero is excluded from the infimum.

Moreover, `1 < ρ` if and only if the growth function extended to nonnegative real radii by
`r ↦ β(⌈r⌉₊)` is quasi-equivalent to `r ↦ exp r`. A finite generating family already makes
`G` finitely generated; no nonemptiness of the family or infinitude of `G` is required.

Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg, summer semester 2022,
version of July 29, 2022, Proposition 5.4.1(1–2) and Proposition 5.1.3(1),
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
public theorem_wanted growthRate_tendsto_inf_and_exponential_iff
    (G : Type*) [Group G] (k : ℕ) (P : Group.Generators G (Fin k)) :
    Filter.Tendsto (fun n : ℕ => (P.growth n : ℝ) ^ ((1 : ℝ) / n))
      Filter.atTop (nhds (growthRate P)) ∧
    growthRate P =
      (⨅ n : {n : ℕ // 1 ≤ n}, (P.growth n.1 : ℝ) ^ ((1 : ℝ) / n.1)) ∧
    (1 < growthRate P ↔
      GrowthComparison.QuasiEquivalent
        (GrowthComparison.ofNatCeil (growthOrderHom P)) exponentialGrowth)

end MathlibExt.GroupTheory.ExponentialGrowthRateWanted
