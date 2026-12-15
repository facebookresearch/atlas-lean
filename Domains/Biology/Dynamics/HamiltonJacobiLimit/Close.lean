/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Pathwise

/-!
# Closeness on the good event

Draft. On the event where every log-count martingale stays below `c θ / 2` and every clock of
an alive jump is at most `y`, with `y κ ≤ c θ / 2`, the log counts stay within `c θ` of their
compensators, as the pathwise argument requires.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion ProbabilityTheory
open MathlibExt.Probability.Process

namespace Close

variable {m : ℕ+}

theorem mem_support_jumpKernel {K : ℕ} {b d p : Trait → ℝ} {G : ℝ → ℝ} {n z : Population m}
    (hz : z ∈ (jumpKernel K m b d p G n).support) : z = n ∨ ∃ e, z = successor m e n := by
  unfold jumpKernel EventJumpHold.jumpPMF at hz
  split_ifs at hz with h
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    exact Or.inl hz
  · rw [PMF.support_map] at hz
    obtain ⟨e, -, rfl⟩ := hz
    exact Or.inr ⟨e, rfl⟩

/-- The log-count jumps from a good state are at most `2 / K^a`. -/
theorem abs_log_le {K : ℕ} (hK : 1 < K) {b d p : Trait → ℝ} {G : ℝ → ℝ} {a M L' : ℝ}
    {y z : Population m} (hy : Good.GoodState K m a M L' y)
    (hz : z ∈ (jumpKernel K m b d p G y).support) (i : Fin (m : ℕ)) :
    |Real.log (z i) - Real.log (y i)| ≤ 2 / (K : ℝ) ^ a := by
  have hN := Good.rpow_le_of_le_exponent hK (by have := hy.1 i; omega) (hy.2.1 i)
  have hN0 : (0 : ℝ) < (K : ℝ) ^ a := by positivity
  rcases mem_support_jumpKernel hz with rfl | ⟨e, rfl⟩
  · rw [sub_self, abs_zero]; positivity
  · exact (LogCount.abs_log_successor_sub_le e (hy.1 i)).trans
      (div_le_div_of_nonneg_left (by norm_num) hN0 hN)

section Event

variable {K : ℕ} {b d p : Trait → ℝ} {G : ℝ → ℝ} {a M L' : ℝ}

/-- The good set. -/
def U (K : ℕ) (m : ℕ+) (a M L' : ℝ) : Set (Population m) := {n | Good.GoodState K m a M L' n}

/-- The log-count martingale of vertex `i`. -/
noncomputable def logMart (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) (a M L' t : ℝ)
    (x : Population m) (i : Fin (m : ℕ)) : ℕ → Noise m → ℝ :=
  StepMartingale.mart (Compensated.alive (EventJumpHold.holdRate (eventRate K m b d p G)) x
      (U K m a M L') t) (fun j ω => ctmcJumpChain x ω j)
    (Compensated.test (jumpKernel K m b d p G) (fun n => Real.log (n i)) (2 / (K : ℝ) ^ a)
      (U K m a M L'))

/-- The log-count drift of vertex `i`. -/
noncomputable def logDrift (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) (a : ℝ)
    (i : Fin (m : ℕ)) : Population m → ℝ :=
  Compensated.drift (jumpKernel K m b d p G) (fun n => Real.log (n i)) (2 / (K : ℝ) ^ a)

theorem hκU (hK : 1 < K) (i : Fin (m : ℕ)) :
    ∀ y ∈ U K m a M L', ∀ z ∈ (jumpKernel K m b d p G y).support,
      |Real.log (z i) - Real.log (y i)| ≤ 2 / (K : ℝ) ^ a :=
  fun _ hy _ hz => abs_log_le hK hy hz i

/-- **Closeness at jump times.** -/
theorem close2 (hK : 1 < K) {θ t : ℝ} (x : Population m) {ω : Noise m}
    (hsupp : ∀ j y, (ω j).1 y ∈ (jumpKernel K m b d p G y).support) (hE : ∀ j, 0 ≤ (ω j).2)
    (hmart : ∀ i j, |logMart K m b d p G a M L' t x i j ω| ≤ Real.log K * θ / 2) (hθ : 0 ≤ θ)
    {N : ℕ} (i : Fin (m : ℕ)) (k : ℕ)
    (hgood : ∀ j < k, Good.GoodState K m a M L' (ctmcJumpChain x ω j))
    (hTk : JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x ω k ≤ t)
    (hkN : k ≤ N) :
    |Real.log (ctmcJumpChain x ω k i) - Real.log (x i) -
      CompTime.compN (EventJumpHold.holdRate (eventRate K m b d p G)) (logDrift K m b d p G a i)
        x ω N (JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x ω k)| ≤
      Real.log K * θ := by
  have hq0 : ∀ y, 0 < EventJumpHold.holdRate (eventRate K m b d p G) y :=
    EventJumpHold.holdRate_pos _ (fun e y => le_max_left _ _)
  have hmono := CadlagPath.jumpTime_mono hq0 hE (x := x)
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  rw [Pathwise.compN_jumpTime hq0 _ x hE hkN]
  have halive : ∀ j < k, ω ∈ Compensated.alive (EventJumpHold.holdRate (eventRate K m b d p G))
      x (U K m a M L') t j := fun j hj =>
    ⟨fun j' hj' => hgood j' (lt_of_le_of_lt hj' hj), (hmono hj.le).trans hTk⟩
  have h := Compensated.mart_eq_of_lt (P := jumpKernel K m b d p G) (f := fun n => Real.log (n i))
    (κ := 2 / (K : ℝ) ^ a) (U := U K m a M L') (hκU hK i) _ x t hsupp halive
  have hm := hmart i k
  unfold logMart at hm
  rw [h] at hm
  unfold logDrift
  have : 0 ≤ Real.log K * θ := mul_nonneg hlogK.le hθ
  linarith [abs_nonneg (Real.log (ctmcJumpChain x ω k i) - Real.log (x i) -
    ∑ j ∈ Finset.range k, (ω j).2 * Compensated.drift (jumpKernel K m b d p G)
      (fun n => Real.log (n i)) (2 / (K : ℝ) ^ a) (ctmcJumpChain x ω j))]

/-- **Closeness on holding intervals.** -/
theorem close1 (hK : 1 < K) {θ t y : ℝ} (x : Population m) {ω : Noise m}
    (hsupp : ∀ j y, (ω j).1 y ∈ (jumpKernel K m b d p G y).support) (hE : ∀ j, 0 ≤ (ω j).2)
    (hmart : ∀ i j, |logMart K m b d p G a M L' t x i j ω| ≤ Real.log K * θ / 2)
    (hclock : ∀ j, ω ∈ Compensated.alive (EventJumpHold.holdRate (eventRate K m b d p G)) x
      (U K m a M L') t j → (ω j).2 ≤ y)
    (hyκ : y * (2 / (K : ℝ) ^ a) ≤ Real.log K * θ / 2) {N : ℕ} (i : Fin (m : ℕ)) (j : ℕ)
    (s : ℝ) (hgood : ∀ j' ≤ j, Good.GoodState K m a M L' (ctmcJumpChain x ω j'))
    (h1 : JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x ω j ≤ s)
    (h2 : s < JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x ω (j + 1))
    (hst : s ≤ t) (hjN : j < N) :
    |Real.log (ctmcJumpChain x ω j i) - Real.log (x i) -
      CompTime.compN (EventJumpHold.holdRate (eventRate K m b d p G)) (logDrift K m b d p G a i)
        x ω N s| ≤ Real.log K * θ := by
  have hq0 : ∀ y, 0 < EventJumpHold.holdRate (eventRate K m b d p G) y :=
    EventJumpHold.holdRate_pos _ (fun e y => le_max_left _ _)
  have hκ : (0 : ℝ) ≤ 2 / (K : ℝ) ^ a := by positivity
  rw [CompTime.compN_eq hq0 _ x hE hjN h1 h2]
  have hU : ω ∈ Compensated.inU x (U K m a M L') j := fun j' hj' => hgood j' hj'
  have h := CompTime.abs_sub_comp_le (P := jumpKernel K m b d p G) (f := fun n => Real.log (n i))
    (κ := 2 / (K : ℝ) ^ a) (U := U K m a M L') (hκU hK i) hq0 x t hsupp hE h1 h2 hst hU
  rw [JumpHold.path_eq_ctmcJumpChain hq0 hE h1 h2] at h
  have hm := hmart i j
  unfold logMart at hm
  have hc := hclock j ⟨hU, h1.trans hst⟩
  have hD := Compensated.abs_drift_le (P := jumpKernel K m b d p G)
    (f := fun n => Real.log (n i)) hκ (ctmcJumpChain x ω j)
  have hED : (ω j).2 * |Compensated.drift (jumpKernel K m b d p G) (fun n => Real.log (n i))
      (2 / (K : ℝ) ^ a) (ctmcJumpChain x ω j)| ≤ y * (2 / (K : ℝ) ^ a) :=
    mul_le_mul hc hD (abs_nonneg _) ((hE j).trans hc)
  unfold logDrift
  linarith

/-- On good states, the holding rate times the log-count drift is the generator. -/
theorem hqD (hK : 1 < K) (i : Fin (m : ℕ)) (y : Population m)
    (hy : Good.GoodState K m a M L' y) :
    EventJumpHold.holdRate (eventRate K m b d p G) y * logDrift K m b d p G a i y =
      LogCount.Lf K m b d p G y i := by
  have hN := Good.rpow_le_of_le_exponent hK (by have := hy.1 i; omega) (hy.2.1 i)
  have hN0 : (0 : ℝ) < (K : ℝ) ^ a := by positivity
  have hκ : (0 : ℝ) ≤ 2 / (K : ℝ) ^ a := by positivity
  exact Generator.holdRate_mul_drift (eventRate K m b d p G) (successor m)
    (fun _ _ => le_max_left _ _) (fun n => Real.log (n i)) hκ y fun e =>
      (LogCount.abs_log_successor_sub_le e (hy.1 i)).trans
        (div_le_div_of_nonneg_left (by norm_num) hN0 hN)

end Event

end Close

end WantedExt.Biology.HamiltonJacobiLimitWanted
