/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.PathFacts

/-!
# Per-sample consequences outside the bad event

Draft. For one sample with a good initial population and a noise outside the bad event, the path is
good up to the rescaled horizon `T`, and the rescaled compensators have discrete gradients bounded
by `δ Dg`, Lipschitz time increments, and the right initial values.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open Set Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion ProbabilityTheory
open MathlibExt.Probability.Process

namespace Omega

variable {m : ℕ+} {K : ℕ} {b d p : Trait → ℝ} {G : ℝ → ℝ}
  {bbar dbar pbar pmin Lp Lbd a a₁ M L' θ CR Bmax Ainit T y : ℝ}

/-- The gradient constant of `bounds_of_good` at horizon `T log K`. -/
noncomputable def Dg (K : ℕ) (m : ℕ+) (G : ℝ → ℝ) (bbar dbar pbar pmin Lp Lbd a a₁ θ CR Bmax Ainit
    T : ℝ) : ℝ :=
  Ainit + Lp / pmin * (Bmax - a₁) +
    (Lbd + Lp / pmin * bbar + Lp / pmin * pbar * Real.exp 1 * ∑ ℓ, Slopes.wt K m G ℓ +
      (Lp / pmin * Lp * spacing m + pbar * (2 * Real.log K * (Lp / pmin) * θ +
        4 * Real.log K * θ / spacing m)) * CR +
      (2 / spacing m + Lp / pmin) * ((bbar + 2 * dbar + pbar * CR) / (K : ℝ) ^ a)) *
      (T * Real.log K / Real.log K)

theorem facts
    (S : Package.Setup K m b d p G bbar dbar pbar pmin Lp Lbd a a₁ M L' θ CR Bmax Ainit
      (T * Real.log K) y)
    {x : Population m} (I : Package.Init K m a a₁ M L' Bmax Ainit x) {η : Noise m}
    (hN : Package.NoiseOK K m b d p G x η)
    (hnb : η ∉ GoodEvent.bad K m b d p G a M L' (T * Real.log K) θ y x) (hT0 : 0 ≤ T) :
    ∃ N, PathFacts.GoodPath K m b d p G a M L' θ T x η N ∧
      ∀ u ∈ Icc 0 T, ∀ i, |PathFacts.Ahat K m b d p G a x η N (i + 1) u -
        PathFacts.Ahat K m b d p G a x η N i u| ≤
          spacing m * Dg K m G bbar dbar pbar pmin Lp Lbd a a₁ θ CR Bmax Ainit T := by
  obtain ⟨N, hTN, hgood, hcl⟩ := Package.good_path S I hN hnb
  set q := EventJumpHold.holdRate (eventRate K m b d p G)
  have hq0 : ∀ y, 0 < q y := EventJumpHold.holdRate_pos _ (fun e y => le_max_left _ _)
  have hmono := CadlagPath.jumpTime_mono hq0 hN.hE (x := x)
  have hkN : ∀ k, JumpHold.jumpTime q x η k ≤ T * Real.log K → k < N := fun k hk => by
    by_contra h; push Not at h; exact absurd (hmono h) (by linarith)
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast S.hK)
  refine ⟨N, ⟨S.hK, hN.hE, hT0, hTN, hgood, hcl⟩, fun u hu i => ?_⟩
  have hτt : u ≤ T * Real.log K / Real.log K := by
    rw [mul_div_assoc, div_self hlogK.ne', mul_one]; exact hu.2
  have hb := Pathwise.bounds_of_good S.hK S.hb S.hd S.hp S.hG0 S.hbb S.hdb S.hpb S.hpmin S.hpm
    S.hLp S.hLbd S.hpLip S.hbdLip S.hθ.le S.hbdpos S.hR x I.hxa I.hxB I.hxf I.hxb η hN.hE
    (Close.logDrift K m b d p G a) N (fun i y hy => Close.hqD S.hK i y hy) hkN
    (fun i j s _ h1 h2 hst => hcl i j s h1 h2 hst) hgood hu.1 hτt
  simp only at hb
  obtain ⟨-, -, hf, hbk⟩ := hb
  have hδ : 0 < spacing m := by unfold spacing; positivity
  have h1 := hf i
  have h2 := hbk (i + 1)
  rw [add_sub_cancel_right] at h2
  unfold PathFacts.Ahat
  rw [abs_le]
  constructor
  · have := (div_le_iff₀ hδ).1 h2
    unfold Dg
    nlinarith
  · have := (div_le_iff₀ hδ).1 h1
    unfold Dg
    nlinarith

end Omega

end WantedExt.Biology.HamiltonJacobiLimitWanted
