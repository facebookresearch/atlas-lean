/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfRatio

/-!
# Zeckendorf ratio boundary cases

For the period $(1,0)$, dropping the last digit from the maximal word $(1,0)$ leaves $1$.
It cannot end a proper block on the next digit: the maximal digit there is zero.
The second test takes the increment slope exactly at its permitted lower bound.
-/

namespace MetaMathlibExt

example : (fun i : ℕ => if i = 0 then 1 else 0) ∈ lStarCollection [1, 0] := by
  have hmem : periodicTheta [1, 0] 2 ∈ periodicZeckendorfCollection [1, 0] := by
    refine ⟨[(periodicTheta [1, 0] 2, 0, 2)], ?_, by simp, by simp⟩
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨by decide, by decide, Or.inl ⟨rfl, rfl⟩⟩
  have hθ : periodicTheta [1, 0] 2 = Finsupp.single 1 1 := by
    simp [periodicTheta, Finset.sum_range_succ]
  rw [hθ] at hmem
  obtain ⟨I, hI⟩ := exists_lStarBlockSum_reverse_prefix (by decide) (by decide) hmem
    (b := 1) (fun j hj => by simp [hj.ne'])
  refine ⟨fun hz => by simpa using congrFun hz 0, I, ?_⟩
  convert hI using 1
  funext i
  cases i <;> simp

example {L L' : List ℕ} (hp : IsPeriodicZeckendorfPair L L') {Q Q' : ℕ → ℝ}
    (hQ : IsLStarFundamentalSequence L Q) (hQ' : IsLStarFundamentalSequence L' Q')
    {ε : ℕ → ℕ} (hε : ε ∈ lStarCollection L') (hx : Q' 0 ≤ zeckendorfRealEval Q' ε)
    {d : ℝ} (hd : 0 < d) :
    zeckendorfRealEval Q (zeckendorfRevBar L ε) / zeckendorfRealEval Q' ε ^ Real.logb (Q' 0) (Q 0) <
      (zeckendorfRealEval Q (zeckendorfRevBar L ε) +
        (Q 0 / Q' 0) ^ zeckendorfGenericExponent Q Q' * d) /
        (zeckendorfRealEval Q' ε + d) ^ Real.logb (Q' 0) (Q 0) := by
  apply div_rpow_lt_add_div_add_rpow_of_genericBound hp hQ hQ' hε hx hd
  · exact mul_pos (pow_pos (div_pos (hQ.pos 0) (hQ'.pos 0)) _) hd
  · rw [mul_div_cancel_right₀ _ hd.ne']

end MetaMathlibExt
