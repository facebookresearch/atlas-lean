/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Shrinking sublevels and stability of minimizers

Small diameter near the infimum forces a common limit for minimizing sequences without
compactness. For approximate minimizers of varying objectives, only differences of the
perturbations matter, so the objectives may also have arbitrary additive offsets.
-/

public section

open Filter Set Topology

namespace MathlibExt.Analysis.Variational

variable {X : Type*} [MetricSpace X] {f : X → ℝ} {b : ℝ}

/-- For a lower semicontinuous real function with infimum `b` on a complete metric space,
there is a minimizer to which every minimizing sequence converges if and only if, for every
positive tolerance, some sublevel strictly above `b` has all pairwise distances below that
tolerance. -/
theorem minimizing_sequences_iff_small_sublevels [CompleteSpace X]
    (hf : LowerSemicontinuous f) (hb : IsGLB (range f) b) :
    (∃ p, f p = b ∧ ∀ u : ℕ → X, Tendsto (fun n => f (u n)) atTop (𝓝 b) →
      Tendsto u atTop (𝓝 p)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y, f x ≤ b + δ → f y ≤ b + δ → dist x y < ε := by
  have lower (x : X) : b ≤ f x := hb.1 (mem_range_self x)
  let d (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  have hd (n : ℕ) : 0 < d n := pow_pos (by norm_num) n
  have hlim : Tendsto d atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have value (u : ℕ → X) (hu : ∀ n, f (u n) ≤ b + d n) :
      Tendsto (fun n => f (u n)) atTop (𝓝 b) := by
    have ht : Tendsto (fun n => b + d n) atTop (𝓝 b) := by
      simpa using hlim.const_add b
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => lower (u n)) hu
  constructor
  · rintro ⟨p, _, conv⟩ ε hε
    by_contra! bad
    choose u v hu hv hfar using fun n => bad (d n) (hd n)
    have h₁ := Metric.tendsto_nhds.mp (conv u (value u hu)) (ε / 2) (half_pos hε)
    have h₂ := Metric.tendsto_nhds.mp (conv v (value v hv)) (ε / 2) (half_pos hε)
    obtain ⟨n, hn, hn'⟩ := (h₁.and h₂).exists
    linarith [hfar n, dist_triangle_right (u n) (v n) p]
  · intro small
    have approx (n : ℕ) : ∃ x, f x ≤ b + d n := by
      by_contra! h
      have hlow : b + d n ∈ lowerBounds (range f) := by
        rintro _ ⟨x, rfl⟩
        exact (h x).le
      exact (lt_add_of_pos_right b (hd n)).not_ge (hb.2 hlow)
    choose u hu using approx
    have hc : CauchySeq u := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨δ, hδ, pair⟩ := small ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim (Iio_mem_nhds hδ))
      have near (k : ℕ) (hk : N ≤ k) : f (u k) ≤ b + δ :=
        (hu k).trans (add_le_add le_rfl (le_of_lt (hN k hk)))
      exact ⟨N, fun i hi j hj => pair _ _ (near i hi) (near j hj)⟩
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
    have hmin : f p = b := by
      refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (lower p)
      apply (hf.isClosed_preimage (b + δ)).mem_of_tendsto hp
      have near : ∀ᶠ n in atTop, f (u n) < b + δ :=
        value u hu (Iio_mem_nhds (lt_add_of_pos_right b hδ))
      exact near.mono fun _ h => le_of_lt h
    refine ⟨p, hmin, fun v hv => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    obtain ⟨δ, hδ, pair⟩ := small ε hε
    have near : ∀ᶠ n in atTop, f (v n) < b + δ := hv (Iio_mem_nhds (lt_add_of_pos_right b hδ))
    exact near.mono fun n h => pair (v n) p h.le (hmin.le.trans (le_add_of_nonneg_right hδ.le))

/-- Suppose `p` minimizes `f` and every minimizing sequence for `f` converges to `p`.
If the pairwise oscillation of `g n - f` and the optimization errors for `g n` both tend
to zero, then any sequence of such approximate minimizers of `g n` converges to `p`.
No convergence of the additive offsets of `g n` is required. -/
theorem tendsto_of_vanishing_objective_oscillation {p : X}
    (hmin : ∀ x, f p ≤ f x)
    (hconv : ∀ v : ℕ → X, Tendsto (fun n => f (v n)) atTop (𝓝 (f p)) →
      Tendsto v atTop (𝓝 p))
    (g : ℕ → X → ℝ) (u : ℕ → X) {e d : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (hopt : ∀ n x, g n (u n) ≤ g n x + e n)
    (hosc : ∀ n x y, g n x - f x - (g n y - f y) ≤ d n) :
    Tendsto u atTop (𝓝 p) := by
  have ht : Tendsto (fun n => f p + (e n + d n)) atTop (𝓝 (f p)) := by
    simpa using (he.add hd).const_add (f p)
  apply hconv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => hmin (u n)) ?_
  intro n
  change f (u n) ≤ f p + (e n + d n)
  linarith [hopt n p, hosc n p (u n)]

end MathlibExt.Analysis.Variational
