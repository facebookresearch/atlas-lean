/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.MajorityCyclesVanish
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.SocialChoice.MajorityCyclesVanish Filter Topology

-- There are 13 strict weak orders on three candidates.
example : Fintype.card (StrictWeakOrder (Fin 3)) = 13 := by decide

/-- The linear order that ranks the candidates by `rank`, lowest first. -/
private def linear (rank : Fin 3 → Fin 3) (h : IsStrictWeakOrder (Fin 3)
    fun x y => decide (rank x < rank y) = true) : StrictWeakOrder (Fin 3) :=
  ⟨fun x y => decide (rank x < rank y), h⟩

/-- `a > b > c`. -/
private def abc : StrictWeakOrder (Fin 3) := linear ![0, 1, 2] (by decide)

/-- `b > c > a`. -/
private def bca : StrictWeakOrder (Fin 3) := linear ![2, 0, 1] (by decide)

/-- `c > a > b`. -/
private def cab : StrictWeakOrder (Fin 3) := linear ![1, 2, 0] (by decide)

-- The relation "a above b, nothing else" is not a strict weak order: `a` and `c` are
-- incomparable, and so are `c` and `b`, but `a` and `b` are not.
example : ¬ IsStrictWeakOrder (Fin 3) fun x y => decide (x = 0 ∧ y = 1) = true := by decide

-- Condorcet's profile `abc`, `bca`, `cab` has the majority cycle `a > b > c > a`.
example : HasMajorityCycle ![abc, bca, cab] := by decide

-- One voter never forms a majority cycle, so `c_1 = 0` for every distribution.
example (p : StrictWeakOrder (Fin 3) → ℝ) : cycleProb p 1 = 0 := by
  have h : ∀ v : Fin 1 → StrictWeakOrder (Fin 3), ¬ HasMajorityCycle v := by decide
  exact Finset.sum_eq_zero fun v _ => by simp [h v]

-- Nor do two voters: each order adds at most `1` to the three margins of a cyclic direction,
-- which a cycle needs to be positive. So `c_2 = 0` for every distribution, while Condorcet's
-- profile above shows that `c_3 > 0` for a distribution charging its three orders.
example (p : StrictWeakOrder (Fin 3) → ℝ) : cycleProb p 2 = 0 := by
  have h : ∀ v : Fin 2 → StrictWeakOrder (Fin 3), ¬ HasMajorityCycle v := by decide +kernel
  exact Finset.sum_eq_zero fun v _ => by simp [h v]

/-! The point mass on `a > b > c`: its weak majority relation is the transitive order
`a > b > c`, and `p_ab = 1 ≠ 0 = p_ba`, so majority cycles vanish. -/

private noncomputable def pointMass : StrictWeakOrder (Fin 3) → ℝ :=
  fun B => if B = abc then 1 else 0

private theorem prefProb_pointMass (x y : Fin 3) :
    prefProb pointMass x y = if abc.1 x y then 1 else 0 := by
  simp only [prefProb, pointMass]
  rw [Finset.sum_eq_single abc]
  · simp
  · intro B _ hB
    simp [hB]
  · simp

example : Tendsto (cycleProb pointMass) atTop (𝓝 0) := by
  refine cycleProb_tendsto_zero (fun B => by unfold pointMass; split_ifs <;> norm_num)
    (by simp [pointMass]) (fun x y z hxy hyz hxz => ?_) ⟨0, 1, by decide, ?_⟩
  · simp only [prefProb_pointMass]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all [abc, linear]
  · simp only [prefProb_pointMass]
    norm_num [abc, linear]
