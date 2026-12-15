/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Package

/-!
# Facts along a good path in rescaled time

Draft. On a path that stays good up to the horizon `T log K`, with log counts close to their
truncated compensators, the rescaled compensators `Â` are continuous, have one-sided derivatives
given by the log-count generator at the current (right) and previous (left) states, and are
`θ`-close to the exponents of both states.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion ProbabilityTheory
open MathlibExt.Probability.Process

namespace PathFacts

variable {m : ℕ+}

/-- The rescaled truncated compensator of the log count at trait `i`. -/
noncomputable def Ahat (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) (a : ℝ)
    (x : Population m) (η : Noise m) (N : ℕ) (i : Fin (m : ℕ)) (u : ℝ) : ℝ :=
  exponent K (x i) + CompTime.compN (EventJumpHold.holdRate (eventRate K m b d p G))
    (Close.logDrift K m b d p G a i) x η N (u * Real.log K) / Real.log K

/-- The state just before rescaled time `u`. -/
noncomputable def Yl (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) (x : Population m)
    (η : Noise m) (N : ℕ) (u : ℝ) : Population m := by
  classical
  exact ctmcJumpChain x η (Nat.findGreatest (fun n =>
    JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η n < u * Real.log K) N)

theorem hasDerivWithinAt_rescale_left {F : ℝ → ℝ} {v c t : ℝ} (hc : 0 < c)
    (hF : HasDerivWithinAt F v (Iic (t * c)) (t * c)) :
    HasDerivWithinAt (fun u => F (u * c) / c) v (Iic t) t := by
  have hmap : MapsTo (fun u : ℝ => u * c) (Iic t) (Iic (t * c)) := fun u hu =>
    mul_le_mul_of_nonneg_right hu hc.le
  have h := hF.comp t ((hasDerivWithinAt_id t (Iic t)).mul_const c) hmap
  have h2 : HasDerivWithinAt (fun u => F (u * c) / c) (v * (1 * c) / c) (Iic t) t :=
    h.div_const c
  rwa [one_mul, mul_div_assoc, div_self hc.ne', mul_one] at h2

theorem continuous_Ahat (K : ℕ) (b d p : Trait → ℝ) (G : ℝ → ℝ) (a : ℝ) (x : Population m)
    (η : Noise m) (N : ℕ) (i : Fin (m : ℕ)) : Continuous (Ahat K m b d p G a x η N i) := by
  unfold Ahat
  exact continuous_const.add (((CompTime.continuous_compN _ _ x η N).comp
    (continuous_id.mul continuous_const)).div_const _)

section Facts

variable {K : ℕ} {b d p : Trait → ℝ} {G : ℝ → ℝ} {a M L' θ T : ℝ} {x : Population m}
  {η : Noise m} {N : ℕ}

/-- The hypotheses delivered by `Package.good_path`, at horizon `T log K`. -/
structure GoodPath (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) (a M L' θ T : ℝ)
    (x : Population m) (η : Noise m) (N : ℕ) : Prop where
  hK : 1 < K
  hE : ∀ j, 0 ≤ (η j).2
  hT0 : 0 ≤ T
  hTN : T * Real.log K < JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η N
  hgood : ∀ k, JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η k ≤
    T * Real.log K → Good.GoodState K m a M L' (ctmcJumpChain x η k)
  hcl : ∀ i j s, JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η j ≤ s →
    s < JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η (j + 1) →
    s ≤ T * Real.log K → |Real.log (ctmcJumpChain x η j i) - Real.log (x i) -
      CompTime.compN (EventJumpHold.holdRate (eventRate K m b d p G))
        (Close.logDrift K m b d p G a i) x η N s| ≤ Real.log K * θ

theorem hold (P : GoodPath K m b d p G a M L' θ T x η N) {u : ℝ} (hu : u ∈ Icc 0 T) :
    ∃ j, JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η j ≤
        u * Real.log K ∧
      u * Real.log K < JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η
        (j + 1) ∧ j < N ∧
      populationPath K m b d p G x η (u * Real.log K) = ctmcJumpChain x η j ∧
      Good.GoodState K m a M L' (ctmcJumpChain x η j) := by
  set q := EventJumpHold.holdRate (eventRate K m b d p G)
  have hq0 : ∀ y, 0 < q y := EventJumpHold.holdRate_pos _ (fun e y => le_max_left _ _)
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast P.hK)
  have hmono := CadlagPath.jumpTime_mono hq0 P.hE (x := x)
  have hs0 : 0 ≤ u * Real.log K := mul_nonneg hu.1 hlogK.le
  have hsT : u * Real.log K ≤ T * Real.log K := mul_le_mul_of_nonneg_right hu.2 hlogK.le
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · have := P.hTN; rw [h0] at this; simp [JumpHold.jumpTime] at this
      nlinarith [P.hT0]
    · exact h0
  have hsk : u * Real.log K < JumpHold.jumpTime q x η (N - 1 + 1) := by
    rw [Nat.sub_add_cancel hN1]; exact lt_of_le_of_lt hsT P.hTN
  obtain ⟨j, hjN, h1, h2⟩ := Pathwise.exists_hold_le hs0 hsk
  refine ⟨j, h1, h2, by omega, JumpHold.path_eq_ctmcJumpChain hq0 P.hE h1 h2,
    P.hgood j (h1.trans hsT)⟩

theorem good_at (P : GoodPath K m b d p G a M L' θ T x η N) {u : ℝ} (hu : u ∈ Icc 0 T) :
    Good.GoodState K m a M L' (populationPath K m b d p G x η (u * Real.log K)) := by
  obtain ⟨j, -, -, -, he, hg⟩ := hold P hu
  rw [he]; exact hg

theorem close_at (P : GoodPath K m b d p G a M L' θ T x η N) {u : ℝ} (hu : u ∈ Icc 0 T)
    (i : Fin (m : ℕ)) :
    |exponent K (populationPath K m b d p G x η (u * Real.log K) i) -
      Ahat K m b d p G a x η N i u| ≤ θ := by
  obtain ⟨j, h1, h2, -, he, -⟩ := hold P hu
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast P.hK)
  have hsT : u * Real.log K ≤ T * Real.log K := mul_le_mul_of_nonneg_right hu.2 hlogK.le
  have h := P.hcl i j _ h1 h2 hsT
  rw [he]
  unfold Ahat
  rw [Pathwise.exponent_eq_log_div, Pathwise.exponent_eq_log_div]
  rw [show Real.log (ctmcJumpChain x η j i) / Real.log K - (Real.log (x i) / Real.log K +
    CompTime.compN (EventJumpHold.holdRate (eventRate K m b d p G))
      (Close.logDrift K m b d p G a i) x η N (u * Real.log K) / Real.log K) =
    (Real.log (ctmcJumpChain x η j i) - Real.log (x i) -
    CompTime.compN (EventJumpHold.holdRate (eventRate K m b d p G))
      (Close.logDrift K m b d p G a i) x η N (u * Real.log K)) / Real.log K by ring]
  rw [abs_div, abs_of_pos hlogK, div_le_iff₀ hlogK]
  linarith

theorem deriv_right (P : GoodPath K m b d p G a M L' θ T x η N) {u : ℝ} (hu : u ∈ Icc 0 T)
    (i : Fin (m : ℕ)) :
    HasDerivWithinAt (Ahat K m b d p G a x η N i)
      (LogCount.Lf K m b d p G (populationPath K m b d p G x η (u * Real.log K)) i) (Ici u) u := by
  obtain ⟨j, h1, h2, hjN, he, hg⟩ := hold P hu
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast P.hK)
  set q := EventJumpHold.holdRate (eventRate K m b d p G)
  have hq0 : ∀ y, 0 < q y := EventJumpHold.holdRate_pos _ (fun e y => le_max_left _ _)
  have hd := CompTime.hasDerivWithinAt_compN hq0 (Close.logDrift K m b d p G a i) x P.hE hjN h1 h2
  have hr := Pathwise.hasDerivWithinAt_rescale hlogK hd
  rw [he, ← Close.hqD P.hK i _ hg]
  exact hr.const_add _

end Facts

end PathFacts

end WantedExt.Biology.HamiltonJacobiLimitWanted
