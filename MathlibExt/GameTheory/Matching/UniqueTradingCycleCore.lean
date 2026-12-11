/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TradingCycleStrategyproof
public import MathlibExt.GameTheory.Matching.TradingCycleCore
public import Mathlib.Data.Set.Finite.Basic

/-! Characterization of the strict core under strict housing preferences.
Use the first leaving round that separates an allocation from TTC. -/
public section

namespace MathlibExt.GameTheory.Matching.HousingMarket
variable {A H : Type*} [Finite A] [Nonempty A] (M : HousingMarket A H)

private theorem trade_permutes_prefix (k : ℕ) :
    Set.BijOn M.ttcTrade {i | M.ttcRound i ≤ k} {i | M.ttcRound i ≤ k} := by
  refine ⟨fun i hi => (show M.ttcRound (M.ttcTrade i) ≤ k by rw [M.ttcRound_ttcTrade]; exact hi),
    M.ttcTrade_bijective.1.injOn, ?_⟩
  intro j hj
  obtain ⟨i, rfl⟩ := M.ttcTrade_bijective.surjective j
  exact ⟨i, (show M.ttcRound i ≤ k by rw [← M.ttcRound_ttcTrade i]; exact hj), rfl⟩

/-- Every allocation immune to weak domination coincides with TTC. Unlike the notion of
Shapley–Scarf weak core, this core is a singleton under strict preferences.
Source: Roth and Postlewaite (1977), Theorem 2. -/
theorem eq_ttcAllocation_of_mem_strictCore {v : A ≃ H} (hv : v ∈ M.strictCore) :
    v = M.ttcAllocation := by
  classical
  by_contra ne
  have dif : ∃ n, ∃ i, M.ttcRound i = n ∧ v i ≠ M.ttcAllocation i := by
    by_contra! H
    exact ne (Equiv.ext fun i => H _ i rfl)
  let k := Nat.find dif
  obtain ⟨i,hi,hvne⟩ := Nat.find_spec dif
  have before (j : A) (hj : M.ttcRound j < k) : v j = M.ttcAllocation j := by
    by_contra en
    exact (Nat.find_min dif hj) ⟨j,rfl,en⟩
  have available (j : A) (hj : M.ttcRound j = k) : M.endowment.symm (v j) ∈ M.ttcRemaining k := by
    apply M.mem_ttcRemaining_of_le_ttcRound
    by_contra! early
    obtain ⟨b,hb⟩ := M.ttcTrade_bijective.surjective (M.endowment.symm (v j))
    have earlier : M.ttcRound b < k := by rw [← M.ttcRound_ttcTrade b,hb]; exact early
    have val : v b = v j := by
      rw [before b earlier,M.ttcAllocation_apply];change M.endowment (M.ttcTrade b) = v j
      rw [hb,M.endowment.apply_symm_apply]
    have eq := v.injective val
    exact (by omega : M.ttcRound b ≠ M.ttcRound j) (congrArg M.ttcRound eq)
  let _ := Fintype.ofFinite A
  let S := {j : A | M.ttcRound j ≤ k}.toFinset
  have mem (j : A) : j ∈ S ↔ M.ttcRound j ≤ k := Set.mem_toFinset
  have bi : Set.BijOn M.ttcTrade (S : Set A) (S : Set A) := by
    simpa only [S,Set.coe_toFinset] using M.trade_permutes_prefix k
  let e : Equiv.Perm S := Equiv.ofBijective _ bi.bijective
  have value (j : S) : M.endowment (e j) = M.ttcAllocation j := (M.ttcAllocation_apply _).symm
  have strict (j : A) (hj : M.ttcRound j = k) (hne : v j ≠ M.ttcAllocation j) :
      (M.pref j).lt (M.ttcAllocation j) (v j) := by
    have mem' := available j hj
    rw [← hj] at mem'
    have uneq : M.endowment.symm (v j) ≠ M.ttcTrade j := by
      intro eq
      apply hne
      rw [M.ttcAllocation_apply];change v j = M.endowment (M.ttcTrade j)
      rw [←eq,M.endowment.apply_symm_apply]
    simpa only [M.ttcAllocation_apply,M.endowment.apply_symm_apply] using
        (M.ttcAssign_best j mem' uneq).1
  apply hv S
  have hi' : i ∈ S := (mem _).mpr (by omega)
  refine ⟨⟨i,hi'⟩, e, fun j => ?_, ⟨⟨i,hi'⟩,?_⟩⟩
  · rw [value]
    by_cases eq : v j = M.ttcAllocation j
    · exact Or.inl eq.symm
    · have le := (mem _).mp j.property
      exact Or.inr (strict j (le_antisymm le (le_of_not_gt fun h => eq (before j h))) eq)
  · rw [value]; exact strict i hi hvne

end MathlibExt.GameTheory.Matching.HousingMarket
