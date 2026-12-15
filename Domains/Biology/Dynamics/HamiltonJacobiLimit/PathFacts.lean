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

theorem Yl_spec (P : GoodPath K m b d p G a M L' θ T x η N) {u : ℝ} (hu : u ∈ Ioc 0 T) :
    ∃ j, JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η j <
        u * Real.log K ∧
      u * Real.log K ≤ JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η
        (j + 1) ∧ j < N ∧ Yl K m b d p G x η N u = ctmcJumpChain x η j := by
  classical
  set q := EventJumpHold.holdRate (eventRate K m b d p G)
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast P.hK)
  have hs0 : 0 < u * Real.log K := mul_pos hu.1 hlogK
  have hsT : u * Real.log K ≤ T * Real.log K := mul_le_mul_of_nonneg_right hu.2 hlogK.le
  set j := Nat.findGreatest (fun n => JumpHold.jumpTime q x η n < u * Real.log K) N with hj
  have h0 : JumpHold.jumpTime q x η 0 < u * Real.log K := by
    simpa [JumpHold.jumpTime] using hs0
  have hjP : JumpHold.jumpTime q x η j < u * Real.log K :=
    Nat.findGreatest_spec (P := fun n => JumpHold.jumpTime q x η n < u * Real.log K)
      (Nat.zero_le N) h0
  have hjN : j ≤ N := Nat.findGreatest_le N
  have hjN' : j < N := by
    rcases lt_or_eq_of_le hjN with h | h
    · exact h
    · exfalso; rw [h] at hjP; linarith [P.hTN]
  have hj1 : ¬ JumpHold.jumpTime q x η (j + 1) < u * Real.log K :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self j) (by omega)
  push Not at hj1
  exact ⟨j, hjP, hj1, hjN', rfl⟩

theorem Yl_good (P : GoodPath K m b d p G a M L' θ T x η N) {u : ℝ} (hu : u ∈ Ioc 0 T) :
    Good.GoodState K m a M L' (Yl K m b d p G x η N u) := by
  obtain ⟨j, h1, -, -, he⟩ := Yl_spec P hu
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast P.hK)
  have hsT : u * Real.log K ≤ T * Real.log K := mul_le_mul_of_nonneg_right hu.2 hlogK.le
  rw [he]; exact P.hgood j (h1.le.trans hsT)

theorem Yl_close (P : GoodPath K m b d p G a M L' θ T x η N) {u : ℝ} (hu : u ∈ Ioc 0 T)
    (i : Fin (m : ℕ)) :
    |exponent K (Yl K m b d p G x η N u i) - Ahat K m b d p G a x η N i u| ≤ θ := by
  obtain ⟨j, h1, h2, -, he⟩ := Yl_spec P hu
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast P.hK)
  have hsT : u * Real.log K ≤ T * Real.log K := mul_le_mul_of_nonneg_right hu.2 hlogK.le
  set q := EventJumpHold.holdRate (eventRate K m b d p G)
  set φ : ℝ → ℝ := fun s => Real.log (ctmcJumpChain x η j i) - Real.log (x i) -
    CompTime.compN q (Close.logDrift K m b d p G a i) x η N s
  have hφc : Continuous φ := continuous_const.sub (CompTime.continuous_compN _ _ x η N)
  -- `|φ| ≤ c θ` on `(T_j, u c)`, hence at `u c`.
  have hφ : |φ (u * Real.log K)| ≤ Real.log K * θ := by
    have hlim : Tendsto (fun s => |φ s|) (𝓝[<] (u * Real.log K)) (𝓝 |φ (u * Real.log K)|) :=
      ((continuous_abs.comp hφc).tendsto _).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    have hmem : Ioo (JumpHold.jumpTime q x η j) (u * Real.log K) ∈ 𝓝[<] (u * Real.log K) :=
      Ioo_mem_nhdsLT h1
    filter_upwards [hmem] with s hs
    exact P.hcl i j s hs.1.le (lt_of_lt_of_le hs.2 h2) (hs.2.le.trans hsT)
  rw [he]
  unfold Ahat
  rw [Pathwise.exponent_eq_log_div, Pathwise.exponent_eq_log_div]
  rw [show Real.log (ctmcJumpChain x η j i) / Real.log K - (Real.log (x i) / Real.log K +
    CompTime.compN q (Close.logDrift K m b d p G a i) x η N (u * Real.log K) / Real.log K) =
    φ (u * Real.log K) / Real.log K by simp only [φ]; ring]
  rw [abs_div, abs_of_pos hlogK, div_le_iff₀ hlogK]
  linarith

theorem deriv_left (P : GoodPath K m b d p G a M L' θ T x η N) {u : ℝ} (hu : u ∈ Ioc 0 T)
    (i : Fin (m : ℕ)) :
    HasDerivWithinAt (Ahat K m b d p G a x η N i)
      (LogCount.Lf K m b d p G (Yl K m b d p G x η N u) i) (Iic u) u := by
  obtain ⟨j, h1, h2, hjN, he⟩ := Yl_spec P hu
  have hg := Yl_good P hu
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast P.hK)
  set q := EventJumpHold.holdRate (eventRate K m b d p G)
  have hq0 : ∀ y, 0 < q y := EventJumpHold.holdRate_pos _ (fun e y => le_max_left _ _)
  have hd := CompTime.hasDerivWithinAt_compN_left hq0 (Close.logDrift K m b d p G a i) x P.hE
    hjN h1 h2
  have hr := hasDerivWithinAt_rescale_left hlogK hd
  rw [he] at hg ⊢
  rw [← Close.hqD P.hK i _ hg]
  exact hr.const_add _

end Facts

end PathFacts

end WantedExt.Biology.HamiltonJacobiLimitWanted
