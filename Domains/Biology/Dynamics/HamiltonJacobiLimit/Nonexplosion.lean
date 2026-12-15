/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Model
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion

/-!
# Non-explosion of the birth–death–mutation population chain

Draft. Every event rate is the positive part of a constant times the count at the event's
source vertex, so the total rate is at most a constant times the total population, an event
changes the total population by at most one, and the Foster–Lyapunov criterion
`JumpHold.ae_tendsto_jumpTime_atTop` with `V = 1 + total population` gives non-explosion from
every initial population.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Probability.Process
open scoped ENNReal NNReal

namespace Nonexplosion

variable {m : ℕ+}

/-- The source vertex of an event: the parent of a birth, a death or a mutant birth. -/
def src : Event m → Fin (m : ℕ)
  | .inl i => i
  | .inr (.inl i) => i
  | .inr (.inr ij) => ij.1

/-- The per-individual rate of an event, before the positive part. -/
noncomputable def coeff (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) : Event m → ℝ
  | .inl i => b (trait m i)
  | .inr (.inl i) => d (trait m i)
  | .inr (.inr ij) =>
      p (trait m ij.1) * spacing m * Real.log K *
        G (((AddCircle.equivIco (1 : ℝ) (-(1 / 2 : ℝ)))
          (trait m ij.1 - trait m ij.2)).val * Real.log K)

theorem eventRate_eq (K : ℕ) (b d p : Trait → ℝ) (G : ℝ → ℝ) (e : Event m)
    (n : Population m) :
    eventRate K m b d p G e n = max 0 ((n (src e) : ℝ) * coeff K m b d p G e) := by
  rcases e with i | i | ij
  · rfl
  · rfl
  · simp only [eventRate, src, coeff]
    ring_nf

/-- The total population. -/
def total (n : Population m) : ℕ := ∑ i, n i

theorem eventRate_le (K : ℕ) (b d p : Trait → ℝ) (G : ℝ → ℝ) (e : Event m)
    (n : Population m) :
    eventRate K m b d p G e n ≤ |coeff K m b d p G e| * (total n : ℝ) := by
  rw [eventRate_eq]
  have hsrc : (n (src e) : ℝ) ≤ (total n : ℝ) := by
    unfold total
    exact_mod_cast Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ _)
  refine max_le (by positivity) ?_
  calc (n (src e) : ℝ) * coeff K m b d p G e ≤ (n (src e) : ℝ) * |coeff K m b d p G e| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ (total n : ℝ) * |coeff K m b d p G e| :=
        mul_le_mul_of_nonneg_right hsrc (abs_nonneg _)
    _ = _ := mul_comm _ _

/-- The sum of the absolute per-individual event rates. -/
noncomputable def rateBound (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) : ℝ :=
  ∑ e : Event m, |coeff K m b d p G e|

theorem rateBound_nonneg (K : ℕ) (b d p : Trait → ℝ) (G : ℝ → ℝ) :
    0 ≤ rateBound K m b d p G :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem holdRate_le (K : ℕ) (b d p : Trait → ℝ) (G : ℝ → ℝ) (n : Population m) :
    EventJumpHold.holdRate (eventRate K m b d p G) n ≤
      1 + rateBound K m b d p G * (total n : ℝ) := by
  have htot : EventJumpHold.totalRate (eventRate K m b d p G) n ≤
      rateBound K m b d p G * (total n : ℝ) := by
    unfold EventJumpHold.totalRate rateBound
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun e _ => eventRate_le K b d p G e n
  have hnn : 0 ≤ EventJumpHold.totalRate (eventRate K m b d p G) n :=
    Finset.sum_nonneg fun e _ => le_max_left _ _
  unfold EventJumpHold.holdRate
  split_ifs
  · have : 0 ≤ rateBound K m b d p G * (total n : ℝ) :=
      mul_nonneg (rateBound_nonneg K b d p G) (by positivity)
    linarith
  · linarith

theorem total_update_le (n : Population m) (i : Fin (m : ℕ)) (v : ℕ) (hv : v ≤ n i + 1) :
    total (Function.update n i v) ≤ total n + 1 := by
  unfold total
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.add_sum_erase _ _
    (Finset.mem_univ i)]
  have : (Finset.univ \ {i}) = Finset.univ.erase i := by
    ext j; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
  rw [this]
  omega

theorem total_successor_le (e : Event m) (n : Population m) :
    total (successor m e n) ≤ total n + 1 := by
  rcases e with i | i | ij
  · exact total_update_le n i _ le_rfl
  · exact total_update_le n i _ (by omega)
  · exact total_update_le n ij.2 _ le_rfl

/-- The Lyapunov function `1 + total population`. -/
def lyap (n : Population m) : ℝ≥0 := ((1 + total n : ℕ) : ℝ≥0)

theorem mem_support_jumpKernel (K : ℕ) (b d p : Trait → ℝ) (G : ℝ → ℝ) {n y : Population m}
    (hy : y ∈ (jumpKernel K m b d p G n).support) :
    total y ≤ total n + 1 := by
  unfold jumpKernel EventJumpHold.jumpPMF at hy
  split_ifs at hy with h
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; omega
  · rw [PMF.support_map] at hy
    obtain ⟨e, -, rfl⟩ := hy
    exact total_successor_le e n

theorem lintegral_lyap_le (K : ℕ) (b d p : Trait → ℝ) (G : ℝ → ℝ) (n : Population m) :
    ∫⁻ y, (lyap y : ℝ≥0∞) ∂(jumpKernel K m b d p G n).toMeasure ≤ (lyap n : ℝ≥0∞) + 1 := by
  have hae : ∀ᵐ y ∂(jumpKernel K m b d p G n).toMeasure,
      (lyap y : ℝ≥0∞) ≤ (lyap n : ℝ≥0∞) + 1 := by
    rw [ae_iff]
    rw [PMF.toMeasure_apply_eq_zero_iff _ (MeasurableSet.of_discrete)]
    rw [Set.disjoint_left]
    intro y hy hbad
    apply hbad
    have := mem_support_jumpKernel K b d p G hy
    simp only [lyap]
    have h2 : ((1 + total y : ℕ) : ℝ≥0∞) ≤ ((1 + total n : ℕ) : ℝ≥0∞) + 1 := by
      exact_mod_cast (by omega : 1 + total y ≤ 1 + total n + 1)
    simpa using h2
  calc ∫⁻ y, (lyap y : ℝ≥0∞) ∂(jumpKernel K m b d p G n).toMeasure
      ≤ ∫⁻ _, ((lyap n : ℝ≥0∞) + 1) ∂(jumpKernel K m b d p G n).toMeasure :=
        lintegral_mono_ae hae
    _ = (lyap n : ℝ≥0∞) + 1 := by simp

theorem drift (K : ℕ) (b d p : Trait → ℝ) (G : ℝ → ℝ) (n : Population m) :
    ENNReal.ofReal (EventJumpHold.holdRate (eventRate K m b d p G) n) *
        ∫⁻ y, (lyap y : ℝ≥0∞) ∂(jumpKernel K m b d p G n).toMeasure ≤
      ENNReal.ofReal (EventJumpHold.holdRate (eventRate K m b d p G) n +
        (1 + rateBound K m b d p G)) * (lyap n : ℝ≥0∞) := by
  set q := EventJumpHold.holdRate (eventRate K m b d p G) n with hq
  have hqpos : 0 < q := EventJumpHold.holdRate_pos _ (fun _ _ => le_max_left _ _) n
  have hA := rateBound_nonneg (m := m) K b d p G
  have hqle := holdRate_le K b d p G n
  refine le_trans (b := ENNReal.ofReal q * ((lyap n : ℝ≥0∞) + 1)) ?_ ?_
  · gcongr
    exact lintegral_lyap_le K b d p G n
  have hV : ((lyap n : ℝ≥0∞)) = ENNReal.ofReal ((1 + total n : ℕ) : ℝ) := by
    rw [ENNReal.ofReal_natCast]; simp [lyap]
  rw [hV, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
    ← ENNReal.ofReal_mul hqpos.le, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast at hqle ⊢
  have ht : (0 : ℝ) ≤ (total n : ℝ) := by positivity
  nlinarith

/-- **Non-explosion from every initial population.** For fixed `K` and `m`, almost surely
under the input law, the jump times of the chain started at every population tend to
infinity. -/
theorem ae_tendsto_jumpTime (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) :
    ∀ᵐ η ∂JumpHold.inputMeasure (jumpKernel K m b d p G), ∀ x : Population m,
      Tendsto (JumpHold.jumpTime (EventJumpHold.holdRate (eventRate K m b d p G)) x η)
        atTop atTop := by
  rw [ae_all_iff]
  intro x
  refine JumpHold.ae_tendsto_jumpTime_atTop (V := lyap)
    (fun y => EventJumpHold.holdRate_pos _ (fun _ _ => le_max_left _ _) y)
    (by have := rateBound_nonneg (m := m) K b d p G; positivity :
      (0 : ℝ) ≤ 1 + rateBound K m b d p G)
    (fun y => drift K b d p G y) ?_ x
  intro M
  refine ⟨1 + rateBound K m b d p G * (M : ℝ), fun y hy => ?_⟩
  refine (holdRate_le K b d p G y).trans ?_
  have hyM : (total y : ℝ) ≤ (M : ℝ) := by
    have : ((1 + total y : ℕ) : ℝ≥0) < M := hy
    have h2 : ((total y : ℕ) : ℝ≥0) ≤ M := by
      refine le_trans ?_ this.le
      exact_mod_cast (by omega : total y ≤ 1 + total y)
    exact_mod_cast h2
  have := rateBound_nonneg (m := m) K b d p G
  nlinarith

/-- **Non-explosion of the driven chains.** If each noise `ξ k` has the input law of the
`k`-th chain, then for every `k`, almost surely the jump times of the chain started at the
(possibly random) initial population `n₀ k ω` tend to infinity. No independence is needed:
non-explosion holds almost surely from every initial population at once. -/
theorem ae_tendsto_jumpTime_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m : ℕ → ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (n₀ : (k : ℕ) → Ω → Population (m k)) (ξ : (k : ℕ) → Ω → Noise (m k))
    (hnoise : ∀ k, HasLaw (ξ k) (JumpHold.inputMeasure
      (jumpKernel (k + 2) (m k) b d p G)) P) :
    ∀ k, ∀ᵐ ω ∂P, Tendsto
      (JumpHold.jumpTime (EventJumpHold.holdRate (eventRate (k + 2) (m k) b d p G))
        (n₀ k ω) (ξ k ω)) atTop atTop := by
  intro k
  have h := ae_tendsto_jumpTime (k + 2) (m k) b d p G
  rw [← (hnoise k).map_eq] at h
  filter_upwards [ae_of_ae_map (hnoise k).aemeasurable h] with ω hω
  exact hω (n₀ k ω)

end Nonexplosion

end WantedExt.Biology.HamiltonJacobiLimitWanted
