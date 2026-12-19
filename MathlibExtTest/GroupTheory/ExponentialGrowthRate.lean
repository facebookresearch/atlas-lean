/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ExponentialGrowthRate

open MathlibExt.GroupTheory.ExponentialGrowthRateWanted
open MathlibExt.GroupTheory.JustInfiniteIntermediateGrowthBranchKourovka15Problem17Wanted

#check @growthRate_tendsto_inf_and_exponential_iff

-- The growth rate is at most the root `β(n) ^ (1 / n)` at every positive radius.
example {G : Type} [Group G] {k : ℕ} (P : Group.Generators G (Fin k)) (n : ℕ) (hn : 1 ≤ n) :
    growthRate P ≤ (P.growth n : ℝ) ^ ((1 : ℝ) / n) := by
  rw [(growthRate_tendsto_inf_and_exponential_iff G k P).2.1]
  have hbdd : BddBelow (Set.range fun n : {n : ℕ // 1 ≤ n} =>
      (P.growth n.1 : ℝ) ^ ((1 : ℝ) / n.1)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  exact ciInf_le hbdd ⟨n, hn⟩

-- The roots converge, so their limit superior is the growth rate.
example {G : Type} [Group G] {k : ℕ} (P : Group.Generators G (Fin k)) :
    Filter.limsup (fun n : ℕ => (P.growth n : ℝ) ^ ((1 : ℝ) / n)) Filter.atTop =
      growthRate P :=
  (growthRate_tendsto_inf_and_exponential_iff G k P).1.limsup_eq

-- Growth rate above `1` gives the exponential growth type, and conversely.
example {G : Type} [Group G] {k : ℕ} (P : Group.Generators G (Fin k)) :
    1 < growthRate P ↔
      GrowthComparison.growthType (GrowthComparison.ofNatCeil (growthOrderHom P)) =
        GrowthComparison.growthType exponentialGrowth := by
  rw [GrowthComparison.growthType_eq_iff]
  exact (growthRate_tendsto_inf_and_exponential_iff G k P).2.2
