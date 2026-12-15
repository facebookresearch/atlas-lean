/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Good
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.CompTime

/-!
# The pathwise argument: the path stays good

Draft. Helpers on the truncated compensator at jump times and in rescaled time, and the
induction over jumps showing that, when the observed log counts stay close to their
compensators, every state visited before the horizon is good.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion ProbabilityTheory

namespace Pathwise

variable {S : Type*}

theorem exists_hold_le {q : S → ℝ} {x : S} {ω : ℕ → (S → S) × ℝ} {s : ℝ} (hs : 0 ≤ s) {k : ℕ}
    (hk : s < JumpHold.jumpTime q x ω (k + 1)) :
    ∃ j ≤ k, JumpHold.jumpTime q x ω j ≤ s ∧ s < JumpHold.jumpTime q x ω (j + 1) := by
  classical
  set j := Nat.findGreatest (fun n => JumpHold.jumpTime q x ω n ≤ s) k
  have h0 : JumpHold.jumpTime q x ω 0 ≤ s := by simpa [JumpHold.jumpTime] using hs
  have hjP : JumpHold.jumpTime q x ω j ≤ s :=
    Nat.findGreatest_spec (P := fun n => JumpHold.jumpTime q x ω n ≤ s) (Nat.zero_le k) h0
  refine ⟨j, Nat.findGreatest_le k, hjP, ?_⟩
  by_cases hjk : j < k
  · by_contra hc
    push Not at hc
    exact absurd (Nat.le_findGreatest (P := fun n => JumpHold.jumpTime q x ω n ≤ s)
      (Nat.succ_le_of_lt hjk) hc) (by omega)
  · have : j = k := le_antisymm (Nat.findGreatest_le k) (not_lt.mp hjk)
    rw [this]; exact hk

theorem compN_zero {q : S → ℝ} (hq : ∀ y, 0 < q y) (D : S → ℝ) (x : S)
    {ω : ℕ → (S → S) × ℝ} (hE : ∀ j, 0 ≤ (ω j).2) (N : ℕ) :
    CompTime.compN q D x ω N 0 = 0 := by
  unfold CompTime.compN
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [min_eq_left (JumpHold.jumpTime_nonneg hq hE x _),
    min_eq_left (JumpHold.jumpTime_nonneg hq hE x _), sub_self, mul_zero]

/-- The truncated compensator at a jump time is the clock-weighted sum of drifts. -/
theorem compN_jumpTime {q : S → ℝ} (hq : ∀ y, 0 < q y) (D : S → ℝ) (x : S)
    {ω : ℕ → (S → S) × ℝ} (hE : ∀ j, 0 ≤ (ω j).2) {k N : ℕ} (hkN : k ≤ N) :
    CompTime.compN q D x ω N (JumpHold.jumpTime q x ω k) =
      ∑ j ∈ Finset.range k, (ω j).2 * D (ctmcJumpChain x ω j) := by
  have hmono := CadlagPath.jumpTime_mono hq hE (x := x)
  unfold CompTime.compN
  rw [← Finset.sum_range_add_sum_Ico _ hkN, Finset.sum_eq_zero (s := Finset.Ico k N)
    fun j hj => by
      have hj' := (Finset.mem_Ico.1 hj).1
      rw [min_eq_left (hmono (hj'.trans (Nat.le_succ j))), min_eq_left (hmono hj'), sub_self,
        mul_zero], add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j + 1 ≤ k := Finset.mem_range.mp hj
  rw [min_eq_right (hmono hj'), min_eq_right (hmono (Nat.le_succ j |>.trans hj')),
    CompTime.jumpTime_succ, add_sub_cancel_left]
  unfold JumpHold.holdingTime
  field_simp [(hq (ctmcJumpChain x ω j)).ne']

/-- Rescaled time: `t ↦ F (t c) / c` has right derivative `F'(t c)`. -/
theorem hasDerivWithinAt_rescale {F : ℝ → ℝ} {v c t : ℝ} (hc : 0 < c)
    (hF : HasDerivWithinAt F v (Ici (t * c)) (t * c)) :
    HasDerivWithinAt (fun u => F (u * c) / c) v (Ici t) t := by
  have hmap : MapsTo (fun u : ℝ => u * c) (Ici t) (Ici (t * c)) := fun u hu =>
    mul_le_mul_of_nonneg_right hu hc.le
  have h := hF.comp t ((hasDerivWithinAt_id t (Ici t)).mul_const c) hmap
  have h2 : HasDerivWithinAt (fun u => F (u * c) / c) (v * (1 * c) / c) (Ici t) t :=
    h.div_const c
  exact h2.congr_deriv (by field_simp)

end Pathwise

end WantedExt.Biology.HamiltonJacobiLimitWanted
