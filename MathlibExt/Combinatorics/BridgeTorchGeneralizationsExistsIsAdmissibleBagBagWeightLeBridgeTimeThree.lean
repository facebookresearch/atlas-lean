/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BridgeTorchGeneralizationsIsAdmissibleBagForwardCrossingsOfSingleReturns
import MathlibExt.Combinatorics.BridgeTorchGeneralizationsExistsOptimalScheduleThreeFastestReturns

/-! # An admissible bag bounded by the capacity-three optimal time

For every number of people `n`, some admissible bag for `n` people has weight at most the
optimal capacity-three crossing time `bridgeTime 3 n`. For positive numbers of people, an
optimal schedule with singleton returns gives such a bag through its forward crossings;
for zero people, the empty bag suffices.

Statements from Thang Pang Ern and Gerard Sayson, "Some Generalizations of the
Bridge and Torch Problem", *Journal of Integer Sequences* 29 (2026),
Article 26.5.6 (<https://cs.uwaterloo.ca/journals/JIS/VOL29/Ern/ern6.html>),
Proposition 14, consequence.
-/

set_option autoImplicit false

namespace MetaMathlibExt.BridgeTorchGeneralizations

@[expose] public section

private theorem card_returnCrossings_eq_one (σ : List (Finset ℕ))
    (h : ∀ (i : ℕ) (hi : i < σ.length), Odd i → (σ[i]).card = 1) :
    ∀ A ∈ returnCrossings σ, A.card = 1 := by
  induction σ using forwardCrossings.induct with
  | case1 => simp [returnCrossings, forwardCrossings]
  | case2 a => simp [returnCrossings, forwardCrossings]
  | case3 a b σ ih =>
    intro A hA
    have hA' : A = b ∨ A ∈ returnCrossings σ := by
      cases σ <;> simpa [returnCrossings, forwardCrossings] using hA
    rcases hA' with rfl | hA
    · exact h 1 (by simp) (by decide)
    · apply ih ?_ A hA
      intro i hi hodd
      exact h (i + 2) (by simpa using Nat.add_lt_add_right hi 2) (hodd.add_even even_two)

/-- **Some admissible bag weighs at most the capacity-3 optimal time.** For every natural number
$n$, some admissible bag $F$ for $n$ people has weight $w(F)$ at most the capacity-3 optimal
crossing time $T_3(n)$.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Proposition 14 (`jis-2026-26.5.6-prop-14`), consequence. -/
public theorem exists_isAdmissibleBag_bagWeight_le_bridgeTime_three (n : ℕ) :
    ∃ F, IsAdmissibleBag n F ∧ bagWeight n F ≤ bridgeTime 3 n := by
  by_cases hn : n = 0
  · subst n
    exact ⟨0, by simp [IsAdmissibleBag], by simp [bagWeight]⟩
  · obtain ⟨σ, hσ, hcost, hreturns⟩ :=
      exists_optimal_schedule_three_fastest_returns n (Nat.one_le_iff_ne_zero.mpr hn)
    have hret : ∀ A ∈ returnCrossings σ, A.card = 1 := by
      apply card_returnCrossings_eq_one σ
      intro i hi hodd
      obtain ⟨p, hp, _⟩ := hreturns i hi hodd
      simp [hp]
    obtain ⟨hbag, hweight⟩ :=
      isAdmissibleBag_forwardCrossings_of_single_returns n σ hσ hret
    refine ⟨_, hbag, ?_⟩
    rw [← hweight, hcost]

end

end MetaMathlibExt.BridgeTorchGeneralizations
