/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.HittingTimeClosed

/-!
# Tests for hitting times of closed sets

The clock `u t = t` on `[0, ∞)` first enters the closed set `[1, ∞)` at time `1`, where it is in
the set, and this hitting time is a stopping time for every filtration. For the open set
`(1, ∞)` the first entrance time is again `1`, but the clock is not in the set then, so the
closedness hypothesis of `hittingAfter_mem_of_isClosed` cannot be dropped.
-/

open MeasureTheory Set
open MathlibExt.Probability.HittingTimeClosed
open scoped NNReal

namespace MathlibExtTest.Probability.HittingTimeClosed

variable {Ω : Type*} {m : MeasurableSpace Ω}

-- The clock, as a process on any sample space.
private def clock : ℝ≥0 → Ω → ℝ := fun t _ => t

private theorem continuous_clock (ω : Ω) : Continuous fun t => (clock : ℝ≥0 → Ω → ℝ) t ω :=
  NNReal.continuous_coe

-- The clock enters `[1, ∞)` at time `1`.
theorem hittingAfter_clock_Ici (ω : Ω) :
    hittingAfter (clock : ℝ≥0 → Ω → ℝ) (Ici 1) 0 ω = (1 : ℝ≥0) := by
  refine le_antisymm (hittingAfter_le_of_mem (zero_le (a := (1 : ℝ≥0))) (by simp [clock])) ?_
  by_contra h
  have hlt : hittingAfter (clock : ℝ≥0 → Ω → ℝ) (Ici 1) 0 ω < (1 : ℝ≥0) := lt_of_not_ge h
  have htop : hittingAfter (clock : ℝ≥0 → Ω → ℝ) (Ici 1) 0 ω ≠ ⊤ := ne_top_of_lt hlt
  have hmem := hittingAfter_mem_of_isClosed (continuous_clock ω) isClosed_Ici htop
  lift hittingAfter (clock : ℝ≥0 → Ω → ℝ) (Ici 1) 0 ω to ℝ≥0 using htop with j hj
  simp only [WithTop.untopA, WithTop.untopD_coe, clock, mem_Ici] at hmem
  have : j < 1 := mod_cast hlt
  exact absurd (mod_cast hmem : (1 : ℝ≥0) ≤ j) (not_le.2 this)

-- By time `t`, the clock has entered `[1, ∞)` exactly when `1 ≤ t`.
example (ω : Ω) (t : ℝ≥0) :
    hittingAfter (clock : ℝ≥0 → Ω → ℝ) (Ici 1) 0 ω ≤ t ↔ 1 ≤ t := by
  rw [hittingAfter_le_iff_of_isClosed (continuous_clock ω) isClosed_Ici]
  constructor
  · rintro ⟨j, hj, h1⟩
    exact (mod_cast h1 : (1 : ℝ≥0) ≤ j).trans hj.2
  · intro h
    exact ⟨1, ⟨zero_le, h⟩, by simp [clock]⟩

-- The entrance time into `[1, ∞)` is a stopping time for every filtration.
example (ℱ : Filtration ℝ≥0 m) :
    IsStoppingTime ℱ (hittingAfter (clock : ℝ≥0 → Ω → ℝ) (Ici 1) 0) :=
  isStoppingTime_hittingAfter_of_isClosed (fun _ => measurable_const) continuous_clock
    isClosed_Ici 0

-- For the open set `(1, ∞)` the entrance time is still `1`, but the clock is not in the set then:
-- a finite hitting time of a set that is not closed need not be attained.
example (ω : Ω) :
    hittingAfter (clock : ℝ≥0 → Ω → ℝ) (Ioi 1) 0 ω = (1 : ℝ≥0) ∧
      (clock : ℝ≥0 → Ω → ℝ) (hittingAfter (clock : ℝ≥0 → Ω → ℝ) (Ioi 1) 0 ω).untopA ω ∉
        Ioi 1 := by
  have hval : hittingAfter (clock : ℝ≥0 → Ω → ℝ) (Ioi 1) 0 ω = (1 : ℝ≥0) := by
    classical
    have hex : ∃ j, 0 ≤ j ∧ (clock : ℝ≥0 → Ω → ℝ) j ω ∈ Ioi 1 := ⟨2, zero_le, by simp [clock]⟩
    rw [hittingAfter, ite_eq_left hex]
    congr 1
    have hset : {i : ℝ≥0 | 0 ≤ i ∧ (clock : ℝ≥0 → Ω → ℝ) i ω ∈ Ioi 1} = Ioi 1 := by
      ext i
      simp [clock]
    rw [hset, csInf_Ioi]
  refine ⟨hval, ?_⟩
  rw [hval]
  simp [clock, WithTop.untopA]

end MathlibExtTest.Probability.HittingTimeClosed
