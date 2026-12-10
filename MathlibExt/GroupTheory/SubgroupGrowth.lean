/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupGrowth
public import MathlibExt.GroupTheory.GrowthComparison
import MathlibExt.GroupTheory.GroupGrowthGenerators

/-!
# Growth of finitely generated subgroups

`MathlibExt.GroupTheory.SubgroupGrowthWanted.growthFunction` extends the discrete growth
of a finite generating family to nonnegative real radii using the natural ceiling.

## Main results

* `MathlibExt.GroupTheory.SubgroupGrowthWanted.growth_quasiDominated_of_subgroup`:
  a finitely generated subgroup grows no faster than its finitely generated ambient group.

Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg lecture notes,
summer semester 2022, version of July 29, 2022, Proposition 5.2.11:
<https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf>.
-/

open scoped NNReal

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
public theorem growth_quasiDominated_of_subgroup {G ι κ : Type*} [Group G]
    [Finite ι] [Finite κ] (S : Group.Generators G ι) (H : Subgroup G)
    (T : Group.Generators H κ) :
    GrowthComparison.QuasiDominated (growthFunction T) (growthFunction S)
    := by
  obtain ⟨K, hK⟩ := S.exists_wordLength_le_mul_of_monoidHom T H.subtype
  have hgrowth (n : ℕ) : T.growth n ≤ S.growth (K * n) := by
    have := S.finite_wordLength_le (K * n)
    exact Nat.card_le_card_of_injective
      (fun h : {h : H // T.wordLength h ≤ n} =>
        (⟨h.1.1, (hK h.1).trans (Nat.mul_le_mul_left K h.2)⟩ :
          {g : G // S.wordLength g ≤ K * n}))
      (fun a b hab => Subtype.ext (Subtype.ext (congrArg
        (fun g : {g : G // S.wordLength g ≤ K * n} => g.1) hab)))
  let c : ℝ≥0 := K + 1
  have hc : 1 ≤ c := by
    exact le_add_of_nonneg_left zero_le
  refine ⟨c, c, zero_lt_one.trans_le hc, zero_lt_one.trans_le hc, fun r => ?_⟩
  have hceil : (⌈(r : ℝ)⌉₊ : ℝ≥0) ≤ r + 1 := by
    exact_mod_cast (Nat.ceil_lt_add_one (R := ℝ) r.2).le
  have hr : ((K * ⌈(r : ℝ)⌉₊ : ℕ) : ℝ≥0) ≤ c * r + c := by
    calc
      _ = (K : ℝ≥0) * (⌈(r : ℝ)⌉₊ : ℝ≥0) := Nat.cast_mul _ _
      _ ≤ (K : ℝ≥0) * (r + 1) := mul_le_mul_of_nonneg_left hceil zero_le
      _ ≤ c * (r + 1) := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) zero_le
      _ = c * r + c := by rw [mul_add, mul_one]
  have hbound : growthFunction T r ≤
      growthFunction S ((K * ⌈(r : ℝ)⌉₊ : ℕ) : ℝ≥0) := by
    change (T.growth ⌈(r : ℝ)⌉₊ : ℝ≥0) ≤
      (S.growth ⌈(((K * ⌈(r : ℝ)⌉₊ : ℕ) : ℝ≥0) : ℝ)⌉₊ : ℝ≥0)
    simp only [NNReal.coe_natCast, Nat.ceil_natCast]
    exact_mod_cast hgrowth ⌈(r : ℝ)⌉₊
  calc
    growthFunction T r ≤ growthFunction S (c * r + c) :=
      hbound.trans ((growthFunction S).monotone hr)
    _ ≤ c * growthFunction S (c * r + c) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc
        (show 0 ≤ growthFunction S (c * r + c) from zero_le)
    _ ≤ c * growthFunction S (c * r + c) + c := le_add_of_nonneg_right zero_le

end MathlibExt.GroupTheory.SubgroupGrowthWanted
