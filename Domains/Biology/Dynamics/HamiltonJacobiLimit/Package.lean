/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.GoodEvent
public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Pathwise

/-!
# The pathwise package on the complement of the bad event

Draft. For fixed `K`, with the model constants and margin inequalities bundled in `Setup`, a
good initial population and a noise outside the bad event (with the almost-sure step properties)
give a good path up to the horizon, closeness of log counts to the compensators, and the
compensator bounds.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion ProbabilityTheory
open MathlibExt.Probability.Process

namespace Package

variable {m : ℕ+}

/-- The fixed-`K` hypotheses. -/
structure Setup (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (bbar dbar pbar pmin Lp Lbd a a₁ M L' θ CR Bmax Ainit t y : ℝ) : Prop where
  hK : 1 < K
  hb : ∀ x, 0 ≤ b x
  hd : ∀ x, 0 ≤ d x
  hp : ∀ x, 0 ≤ p x
  hG0 : ∀ y, 0 ≤ G y
  hbb : ∀ x, b x ≤ bbar
  hdb : ∀ x, d x ≤ dbar
  hpb : ∀ x, p x ≤ pbar
  hpmin : 0 < pmin
  hpm : ∀ x, pmin ≤ p x
  hLp : 0 ≤ Lp
  hLbd : 0 ≤ Lbd
  hpLip : ∀ x y, |p x - p y| ≤ Lp * dist x y
  hbdLip : ∀ x y, |(b x - d x) - (b y - d y)| ≤ Lbd * dist x y
  ha : 0 < a
  h2 : (2 : ℝ) ≤ (K : ℝ) ^ a
  haθ : a ≤ a₁ - θ
  hθ : 0 < θ
  hbdpos : ∀ x, (bbar + 2 * dbar) / (K : ℝ) ^ a ≤ b x - d x
  hR : ∑ ℓ, Slopes.wt K m G ℓ * Real.exp (Real.log K * (L' * |Grid.rep (trait m ℓ)|)) ≤ CR
  hM : Bmax + ((bbar + Real.exp (2 * Real.log K * θ) * pbar * ∑ ℓ, Slopes.wt K m G ℓ) *
        (1 + 1 / (K : ℝ) ^ a) + 2 * dbar / (K : ℝ) ^ a) * (t / Real.log K) + θ ≤ M
  hL : Ainit + Lp / pmin * (Bmax - a₁) +
        (Lbd + Lp / pmin * bbar + Lp / pmin * pbar * Real.exp 1 * ∑ ℓ, Slopes.wt K m G ℓ +
          (Lp / pmin * Lp * spacing m + pbar * (2 * Real.log K * (Lp / pmin) * θ +
            4 * Real.log K * θ / spacing m)) * CR +
          (2 / spacing m + Lp / pmin) * ((bbar + 2 * dbar + pbar * CR) / (K : ℝ) ^ a)) *
          (t / Real.log K) + 2 * θ / spacing m ≤ L'
  hy : 0 ≤ y
  hyκ : y * (2 / (K : ℝ) ^ a) ≤ Real.log K * θ / 2
  ht : 0 ≤ t

/-- The initial conditions. -/
structure Init (K : ℕ) (m : ℕ+) (a a₁ M L' Bmax Ainit : ℝ) (x : Population m) : Prop where
  hxg : Good.GoodState K m a M L' x
  hxa : ∀ i, a₁ ≤ exponent K (x i)
  hxB : ∀ i, exponent K (x i) ≤ Bmax
  hxf : ∀ i, (exponent K (x (i + 1)) - exponent K (x i)) / spacing m ≤ Ainit
  hxb : ∀ i, (exponent K (x (i - 1)) - exponent K (x i)) / spacing m ≤ Ainit

/-- The almost-sure noise properties. -/
structure NoiseOK (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) (x : Population m)
    (η : Noise m) : Prop where
  hsupp : ∀ j y, (η j).1 y ∈ (jumpKernel K m b d p G y).support
  hE : ∀ j, 0 ≤ (η j).2
  hT : Tendsto (JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η)
    atTop atTop

variable {K : ℕ} {b d p : Trait → ℝ} {G : ℝ → ℝ}
  {bbar dbar pbar pmin Lp Lbd a a₁ M L' θ CR Bmax Ainit t y : ℝ}

/-- **The path stays good outside the bad event.** -/
theorem good_path (S : Setup K m b d p G bbar dbar pbar pmin Lp Lbd a a₁ M L' θ CR Bmax Ainit t y)
    {x : Population m} (I : Init K m a a₁ M L' Bmax Ainit x) {η : Noise m}
    (hN : NoiseOK K m b d p G x η) (hnb : η ∉ GoodEvent.bad K m b d p G a M L' t θ y x) :
    ∃ N : ℕ, t < JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η N ∧
      (∀ k, JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η k ≤ t →
        Good.GoodState K m a M L' (ctmcJumpChain x η k)) ∧
      (∀ i j s, JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η j ≤ s →
        s < JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η (j + 1) →
        s ≤ t → |Real.log (ctmcJumpChain x η j i) - Real.log (x i) -
          CompTime.compN (EventJumpHold.holdRate (eventRate K m b d p G))
            (Close.logDrift K m b d p G a i) x η N s| ≤ Real.log K * θ) := by
  set q := EventJumpHold.holdRate (eventRate K m b d p G)
  have hq0 : ∀ y, 0 < q y := EventJumpHold.holdRate_pos _ (fun e y => le_max_left _ _)
  have hmono := CadlagPath.jumpTime_mono hq0 hN.hE (x := x)
  obtain ⟨N, hNt⟩ := (hN.hT.eventually_gt_atTop t).exists
  have hkN : ∀ k, JumpHold.jumpTime q x η k ≤ t → k < N := fun k hk => by
    by_contra h; push Not at h; exact absurd (hmono h) (by linarith)
  -- The complement of the bad event.
  have hmart : ∀ i j, |Close.logMart K m b d p G a M L' t x i j η| ≤ Real.log K * θ / 2 :=
    fun i j => by
      by_contra h; push Not at h; exact hnb (Or.inl ⟨i, j, h.le⟩)
  have hclock : ∀ j, η ∈ Compensated.alive q x (Close.U K m a M L') t j → (η j).2 ≤ y :=
    fun j hj => by
      by_contra h; push Not at h; exact hnb (Or.inr ⟨j, hj, h⟩)
  have hc1 := fun i j s (hg : ∀ j' ≤ j, Good.GoodState K m a M L' (ctmcJumpChain x η j'))
      (h1 : JumpHold.jumpTime q x η j ≤ s) (h2 : s < JumpHold.jumpTime q x η (j + 1))
      (hst : s ≤ t) =>
    Close.close1 S.hK x hN.hsupp hN.hE hmart hclock S.hyκ (N := N) i j s hg h1 h2 hst
      (hkN j (h1.trans hst))
  have hc2 := fun i k (hg : ∀ j < k, Good.GoodState K m a M L' (ctmcJumpChain x η j))
      (hTk : JumpHold.jumpTime q x η k ≤ t) =>
    Close.close2 S.hK x hN.hsupp hN.hE hmart S.hθ.le (N := N) i k hg hTk (hkN k hTk).le
  have hgood := Pathwise.stays_good S.hK S.hb S.hd S.hp S.hG0 S.hbb S.hdb S.hpb S.hpmin S.hpm
    S.hLp S.hLbd S.hpLip S.hbdLip S.ha S.h2 S.haθ S.hθ.le S.hbdpos S.hR S.hM S.hL x I.hxg
    I.hxa I.hxB I.hxf I.hxb η hN.hE (Close.logDrift K m b d p G a) N
    (fun i y hy => Close.hqD S.hK i y hy) hkN hc1 hc2
  refine ⟨N, hNt, hgood, fun i j s h1 h2 hst => ?_⟩
  exact hc1 i j s (fun j' hj' => hgood j' ((hmono hj').trans (h1.trans hst))) h1 h2 hst

end Package

end WantedExt.Biology.HamiltonJacobiLimitWanted
