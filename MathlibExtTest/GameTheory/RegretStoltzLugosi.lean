/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.RegretStoltzLugosi

set_option autoImplicit false

@[expose] public section

namespace MathlibExtTest.GameTheory.RegretStoltzLugosi

open MathlibExt.GameTheory.Regret
open scoped BigOperators

/-- The pair expert `0 → 1` of two actions. -/
def pair01 : {e : Fin 2 × Fin 2 // e.1 ≠ e.2} := ⟨(0, 1), by decide⟩

/-- Weights putting all the mass on the pair expert `0 → 1`, in a single round. -/
def wTest : Fin 1 → {e : Fin 2 × Fin 2 // e.1 ≠ e.2} → ℝ :=
  fun _ e => if e = pair01 then 1 else 0

/-- The play putting all the mass on action `1`. -/
def pTest : Fin 1 → Fin 2 → ℝ :=
  fun _ i => if i = 1 then 1 else 0

/-- Losses `0` for action `0` and `1` for action `1`. -/
def lossTest : Fin 1 → Fin 2 → ℝ :=
  fun _ i => if i = 1 then 1 else 0

/-- Moving the mass of action `0` to action `1` leaves the point mass at `1` unchanged, so it is
the Stoltz–Lugosi play of the weights on `0 → 1`. -/
theorem isStoltzLugosiPlay_test : IsStoltzLugosiPlay wTest pTest := by
  refine ⟨fun t => ?_, fun t => ?_, fun t i => ?_⟩
  · rw [isSimplex_iff]
    refine ⟨fun e => by unfold wTest; split_ifs <;> norm_num, ?_⟩
    simp [wTest]
  · rw [isSimplex_iff]
    refine ⟨fun i => by unfold pTest; split_ifs <;> norm_num, ?_⟩
    simp [pTest]
  · rw [Finset.sum_eq_single pair01 (fun e _ he => by simp [wTest, he]) (by simp)]
    fin_cases i <;>
      simp [wTest, pair01, pTest, Function.update_apply]

/-- The internal regret of the point mass at `1` against the test losses is `1`, from the switch
`1 → 0`. -/
theorem internalRegret_test : internalRegret pTest lossTest = 1 := by
  rw [internalRegret_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun ab _ => ?_) ?_
  · obtain ⟨a, b⟩ := ab
    fin_cases a <;> fin_cases b <;> simp [pTest, lossTest]
  · refine le_of_eq_of_le ?_ (Finset.le_sup' (fun ab : Fin 2 × Fin 2 =>
      ∑ t, pTest t ab.1 * (lossTest t ab.1 - lossTest t ab.2)) (Finset.mem_univ (1, 0)))
    simp [pTest, lossTest]

/-- By the regret identity, the external regret of the weights against the losses of the
modified plays is then `1` as well. -/
theorem externalRegret_test :
    externalRegret wTest
      (fun t e => ∑ i, pTest t i * lossTest t (Function.update id e.1.1 e.1.2 i)) = 1 := by
  have h := internalRegret_eq_max_zero_externalRegret isStoltzLugosiPlay_test lossTest
  rw [internalRegret_test] at h
  rcases le_total (externalRegret wTest
      (fun t e => ∑ i, pTest t i * lossTest t (Function.update id e.1.1 e.1.2 i))) 0 with h0 | h0
  · rw [max_eq_left h0] at h
    norm_num at h
  · rw [max_eq_right h0] at h
    exact h.symm

end MathlibExtTest.GameTheory.RegretStoltzLugosi
