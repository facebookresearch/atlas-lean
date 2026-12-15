/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Compensated
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Cadlag

/-!
# The compensator in continuous time

Draft. The compensator `∫_0^s q(X u) D(X u) du` of an observable along the jump–hold path, as
a finite sum over the holding intervals, and the bound
`|f(X s) - f(x) - comp(s)| ≤ |M k| + E k |D(Y k)|` for `T k ≤ s < T (k + 1)` while the path is
alive.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open scoped ENNReal

namespace CompTime

variable {S : Type*}

/-- The compensator up to time `s`: `∑_j q(Y j) D(Y j) |[T j, T (j+1)) ∩ [0, s]|`. -/
noncomputable def comp (q D : S → ℝ) (x : S) (ω : ℕ → (S → S) × ℝ) (s : ℝ) : ℝ :=
  open scoped Classical in
  if h : ∃ N, s < JumpHold.jumpTime q x ω N then
    ∑ j ∈ Finset.range (Nat.find h), q (ctmcJumpChain x ω j) * D (ctmcJumpChain x ω j) *
      (min s (JumpHold.jumpTime q x ω (j + 1)) - min s (JumpHold.jumpTime q x ω j))
  else 0

theorem jumpTime_succ (q : S → ℝ) (x : S) (ω : ℕ → (S → S) × ℝ) (j : ℕ) :
    JumpHold.jumpTime q x ω (j + 1) =
      JumpHold.jumpTime q x ω j + JumpHold.holdingTime q x ω j := by
  simp [JumpHold.jumpTime, Finset.sum_range_succ]

/-- The compensator on a holding interval. -/
theorem comp_eq {q : S → ℝ} (hq : ∀ y, 0 < q y) (D : S → ℝ) (x : S)
    {ω : ℕ → (S → S) × ℝ} (hE : ∀ j, 0 ≤ (ω j).2) {s : ℝ} {k : ℕ}
    (hk1 : JumpHold.jumpTime q x ω k ≤ s) (hk2 : s < JumpHold.jumpTime q x ω (k + 1)) :
    comp q D x ω s = ∑ j ∈ Finset.range k, (ω j).2 * D (ctmcJumpChain x ω j) +
      (s - JumpHold.jumpTime q x ω k) * q (ctmcJumpChain x ω k) * D (ctmcJumpChain x ω k) := by
  classical
  have hmono := CadlagPath.jumpTime_mono hq hE (x := x)
  have h : ∃ N, s < JumpHold.jumpTime q x ω N := ⟨k + 1, hk2⟩
  have hfind : Nat.find h = k + 1 := by
    refine (Nat.find_eq_iff h).2 ⟨hk2, fun n hn => ?_⟩
    exact not_lt.mpr ((hmono (Nat.lt_succ_iff.mp hn)).trans hk1)
  simp only [comp, h, ↓reduceDIte, hfind]
  rw [Finset.sum_range_succ, min_eq_left hk2.le, min_eq_right hk1]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j + 1 ≤ k := Finset.mem_range.mp hj
    rw [min_eq_right ((hmono hj').trans hk1), min_eq_right ((hmono (Nat.le_succ j)).trans
      ((hmono hj').trans hk1)), jumpTime_succ, add_sub_cancel_left]
    unfold JumpHold.holdingTime
    field_simp [(hq (ctmcJumpChain x ω j)).ne']
  · ring

variable [MeasurableSpace S]

/-- **The continuous-time compensated observable is controlled by the martingale and the clock
of the current holding interval.** -/
theorem abs_sub_comp_le {P : S → PMF S} {f : S → ℝ} {κ : ℝ} {U : Set S}
    (hκU : ∀ y ∈ U, ∀ z ∈ (P y).support, |f z - f y| ≤ κ) {q : S → ℝ} (hq0 : ∀ y, 0 < q y)
    (x : S) (t : ℝ) {ω : ℕ → (S → S) × ℝ} (hsupp : ∀ j y, (ω j).1 y ∈ (P y).support)
    (hE : ∀ j, 0 ≤ (ω j).2) {s : ℝ} {k : ℕ} (hk1 : JumpHold.jumpTime q x ω k ≤ s)
    (hk2 : s < JumpHold.jumpTime q x ω (k + 1)) (hst : s ≤ t)
    (hU : ω ∈ Compensated.inU x U k) :
    |f (JumpHold.path q x ω s) - f x - comp q (Compensated.drift P f κ) x ω s| ≤
      |StepMartingale.mart (Compensated.alive q x U t) (fun j ω => ctmcJumpChain x ω j)
          (Compensated.test P f κ U) k ω| +
        (ω k).2 * |Compensated.drift P f κ (ctmcJumpChain x ω k)| := by
  have halive : ω ∈ Compensated.alive q x U t k := ⟨hU, hk1.trans hst⟩
  rw [JumpHold.path_eq_ctmcJumpChain hq0 hE hk1 hk2, comp_eq hq0 _ x hE hk1 hk2,
    Compensated.mart_eq hκU q hq0 x t hsupp hE halive]
  set D := Compensated.drift P f κ
  have hH : s - JumpHold.jumpTime q x ω k < JumpHold.holdingTime q x ω k := by
    rw [jumpTime_succ] at hk2; linarith
  have hs0 : 0 ≤ s - JumpHold.jumpTime q x ω k := sub_nonneg.mpr hk1
  have hbd : |(s - JumpHold.jumpTime q x ω k) * q (ctmcJumpChain x ω k) * D (ctmcJumpChain x ω k)|
      ≤ (ω k).2 * |D (ctmcJumpChain x ω k)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_pos (hq0 _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have : JumpHold.holdingTime q x ω k * q (ctmcJumpChain x ω k) = (ω k).2 := by
      unfold JumpHold.holdingTime; field_simp [(hq0 (ctmcJumpChain x ω k)).ne']
    rw [← this]
    exact mul_le_mul_of_nonneg_right hH.le (hq0 _).le
  calc |f (ctmcJumpChain x ω k) - f x - (∑ j ∈ Finset.range k, (ω j).2 * D (ctmcJumpChain x ω j) +
        (s - JumpHold.jumpTime q x ω k) * q (ctmcJumpChain x ω k) * D (ctmcJumpChain x ω k))|
      = |(f (ctmcJumpChain x ω k) - f x - ∑ j ∈ Finset.range k,
          (ω j).2 * D (ctmcJumpChain x ω j)) - (s - JumpHold.jumpTime q x ω k) *
          q (ctmcJumpChain x ω k) * D (ctmcJumpChain x ω k)| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (add_le_add le_rfl hbd)

end CompTime

end WantedExt.Biology.HamiltonJacobiLimitWanted
