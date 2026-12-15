/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.Nonexplosion

/-!
# Càdlàg paths of the interpolated exponents

Draft. A non-explosive jump–hold path with positive rates and nonnegative clocks is
piecewise constant on the intervals between jump times, so its restriction to `[0, T]`,
run at a positive speed, is càdlàg into the (discrete) state space; the interpolated exponents
are a function of the state, hence càdlàg too.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Probability.Process

namespace CadlagPath

/-- A function on `[0, T]` into a space that is locally constant to the right of every point
and eventually constant to the left of every point is càdlàg. -/
theorem isCadlag_of_locallyConstant {T : ℝ} {D : Type*} [TopologicalSpace D]
    (h : Icc (0 : ℝ) T → D)
    (hright : ∀ a : Icc (0 : ℝ) T, ∃ δ > 0, ∀ t : Icc (0 : ℝ) T,
      (a : ℝ) ≤ t → (t : ℝ) < a + δ → h t = h a)
    (hleft : ∀ a : Icc (0 : ℝ) T, ∃ δ > 0, ∃ l : D, ∀ t : Icc (0 : ℝ) T,
      (a : ℝ) - δ < t → (t : ℝ) < a → h t = l) :
    IsCadlag h where
  isRightContinuous a := by
    obtain ⟨δ, hδ, hδh⟩ := hright a
    have hopen : IsOpen {t : Icc (0 : ℝ) T | (t : ℝ) < a + δ} :=
      isOpen_lt continuous_subtype_val continuous_const
    have hmem : {t : Icc (0 : ℝ) T | (t : ℝ) < a + δ} ∈ 𝓝 a :=
      hopen.mem_nhds (by simp only [mem_ofPred_eq]; linarith)
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
    filter_upwards [inter_mem_nhdsWithin (Ioi a) hmem] with t ht
    exact hδh t (le_of_lt ht.1) ht.2
  tendsto_nhdsLT a := by
    obtain ⟨δ, hδ, l, hl⟩ := hleft a
    refine ⟨l, tendsto_const_nhds.congr' ?_⟩
    have hopen : IsOpen {t : Icc (0 : ℝ) T | (a : ℝ) - δ < t} :=
      isOpen_lt continuous_const continuous_subtype_val
    have hmem : {t : Icc (0 : ℝ) T | (a : ℝ) - δ < t} ∈ 𝓝 a :=
      hopen.mem_nhds (by simp only [mem_ofPred_eq]; linarith)
    filter_upwards [inter_mem_nhdsWithin (Iio a) hmem] with t ht
    exact (hl t ht.2 ht.1).symm

variable {S : Type*} {q : S → ℝ}

theorem jumpTime_mono (hq : ∀ x, 0 < q x) {x : S} {η : ℕ → (S → S) × ℝ}
    (hE : ∀ j, 0 ≤ (η j).2) : Monotone (JumpHold.jumpTime q x η) :=
  monotone_nat_of_le_succ fun n => by
    simp only [JumpHold.jumpTime, Finset.sum_range_succ]
    exact le_add_of_nonneg_right (div_nonneg (hE n) (hq _).le)

/-- Every time `s ≥ 0` of a non-explosive chain lies in a holding interval. -/
theorem exists_mem_hold {x : S} {η : ℕ → (S → S) × ℝ}
    (hT : Tendsto (JumpHold.jumpTime q x η) atTop atTop)
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ k, JumpHold.jumpTime q x η k ≤ s ∧ s < JumpHold.jumpTime q x η (k + 1) := by
  classical
  obtain ⟨N, hN⟩ := (hT.eventually_gt_atTop s).exists
  set j := Nat.findGreatest (fun n => JumpHold.jumpTime q x η n ≤ s) N with hj
  have h0 : JumpHold.jumpTime q x η 0 ≤ s := by simpa [JumpHold.jumpTime] using hs
  have hjP : JumpHold.jumpTime q x η j ≤ s :=
    Nat.findGreatest_spec (P := fun n => JumpHold.jumpTime q x η n ≤ s) (Nat.zero_le N) h0
  refine ⟨j, hjP, ?_⟩
  by_contra hcon
  push Not at hcon
  have hjN : j ≤ N := Nat.findGreatest_le N
  rcases eq_or_lt_of_le hjN with h | h
  · rw [h] at hjP; linarith
  · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self j) (Nat.succ_le_of_lt h) hcon

/-- Every time `s > 0` of a non-explosive chain has a last jump time strictly before it. -/
theorem exists_mem_hold_left {x : S} {η : ℕ → (S → S) × ℝ}
    (hT : Tendsto (JumpHold.jumpTime q x η) atTop atTop)
    {s : ℝ} (hs : 0 < s) :
    ∃ k, JumpHold.jumpTime q x η k < s ∧ s ≤ JumpHold.jumpTime q x η (k + 1) := by
  classical
  obtain ⟨N, hN⟩ := (hT.eventually_ge_atTop s).exists
  set j := Nat.findGreatest (fun n => JumpHold.jumpTime q x η n < s) N with hj
  have h0 : JumpHold.jumpTime q x η 0 < s := by simpa [JumpHold.jumpTime] using hs
  have hjP : JumpHold.jumpTime q x η j < s :=
    Nat.findGreatest_spec (P := fun n => JumpHold.jumpTime q x η n < s) (Nat.zero_le N) h0
  refine ⟨j, hjP, ?_⟩
  by_contra hcon
  push Not at hcon
  have hjN : j ≤ N := Nat.findGreatest_le N
  rcases eq_or_lt_of_le hjN with h | h
  · rw [h] at hjP; linarith
  · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self j) (Nat.succ_le_of_lt h) hcon

/-- **A non-explosive jump–hold path is càdlàg.** -/
theorem isCadlag_path [TopologicalSpace S] (hq : ∀ x, 0 < q x) {x : S}
    {η : ℕ → (S → S) × ℝ} (hE : ∀ j, 0 ≤ (η j).2)
    (hT : Tendsto (JumpHold.jumpTime q x η) atTop atTop) {c T : ℝ} (hc : 0 < c) :
    IsCadlag (fun t : Icc (0 : ℝ) T => JumpHold.path q x η (t * c)) := by
  apply isCadlag_of_locallyConstant
  · intro a
    have hs : 0 ≤ (a : ℝ) * c := mul_nonneg a.2.1 hc.le
    obtain ⟨k, hk1, hk2⟩ := exists_mem_hold hT hs
    refine ⟨(JumpHold.jumpTime q x η (k + 1) - a * c) / c, div_pos (by linarith) hc,
      fun t hat htd => ?_⟩
    have ht1 : JumpHold.jumpTime q x η k ≤ (t : ℝ) * c :=
      hk1.trans (mul_le_mul_of_nonneg_right hat hc.le)
    have ht2 : (t : ℝ) * c < JumpHold.jumpTime q x η (k + 1) := by
      have := mul_lt_mul_of_pos_right htd hc
      rw [add_mul, div_mul_cancel₀ _ hc.ne'] at this
      linarith
    rw [JumpHold.path_eq_ctmcJumpChain hq hE ht1 ht2,
      JumpHold.path_eq_ctmcJumpChain hq hE hk1 hk2]
  · intro a
    rcases eq_or_lt_of_le a.2.1 with ha | ha
    · refine ⟨1, one_pos, x, fun t _ hta => ?_⟩
      exfalso
      have := t.2.1
      rw [← ha] at hta
      linarith
    · have hs : 0 < (a : ℝ) * c := mul_pos ha hc
      obtain ⟨k, hk1, hk2⟩ := exists_mem_hold_left hT hs
      refine ⟨(a * c - JumpHold.jumpTime q x η k) / c, div_pos (by linarith) hc,
        JumpHold.path q x η (JumpHold.jumpTime q x η k), fun t htd hta => ?_⟩
      have ht1 : JumpHold.jumpTime q x η k ≤ (t : ℝ) * c := by
        have := mul_lt_mul_of_pos_right htd hc
        rw [sub_mul, div_mul_cancel₀ _ hc.ne'] at this
        linarith
      have ht2 : (t : ℝ) * c < JumpHold.jumpTime q x η (k + 1) :=
        (mul_lt_mul_of_pos_right hta hc).trans_le hk2
      have hk0 : JumpHold.jumpTime q x η k < JumpHold.jumpTime q x η (k + 1) := by linarith
      rw [JumpHold.path_eq_ctmcJumpChain hq hE ht1 ht2,
        JumpHold.path_eq_ctmcJumpChain hq hE le_rfl hk0]

/-- A function on `[0, T]` that factors through a càdlàg map into a discrete space is
càdlàg. -/
theorem isCadlag_of_factor {T : ℝ} {D Y : Type*} [TopologicalSpace D] [DiscreteTopology D]
    [TopologicalSpace Y] (f : Icc (0 : ℝ) T → Y) (h : Icc (0 : ℝ) T → D) (hh : IsCadlag h)
    (hfac : ∀ s t, h s = h t → f s = f t) : IsCadlag f := by
  classical
  rcases isEmpty_or_nonempty (Icc (0 : ℝ) T) with hE | ⟨⟨t₀⟩⟩
  · exact ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩
  let Φ : D → Y := fun n => if hn : ∃ t, h t = n then f hn.choose else f t₀
  have hΦ : f = Φ ∘ h := by
    funext t
    have hn : ∃ s, h s = h t := ⟨t, rfl⟩
    simp only [Function.comp_apply, Φ, hn, ↓reduceDIte]
    exact (hfac _ _ hn.choose_spec).symm
  rw [hΦ]
  exact hh.continuous_comp continuous_of_discreteTopology

end CadlagPath

end WantedExt.Biology.HamiltonJacobiLimitWanted

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Probability.Process

namespace CadlagPath

/-- **The interpolated exponents have càdlàg paths.** -/
theorem ae_isCadlag_interpolated {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m : ℕ → ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ)
    (n₀ : (k : ℕ) → Ω → Population (m k)) (ξ : (k : ℕ) → Ω → Noise (m k))
    (B : ℕ → Ω → ℝ → C(Trait, ℝ))
    (hnoise : ∀ k, HasLaw (ξ k) (JumpHold.inputMeasure
      (jumpKernel (k + 2) (m k) b d p G)) P)
    (hinterpolation : ∀ k ω t x, B k ω t x = interpolate (m k)
      (fun i => exponent (k + 2)
        (populationPath (k + 2) (m k) b d p G (n₀ k ω) (ξ k ω)
          (t * Real.log (k + 2)) i)) x)
    (T : ℝ) :
    ∀ k, ∀ᵐ ω ∂P, IsCadlag (fun t : Set.Icc (0 : ℝ) T => B k ω t) := by
  intro k
  have hnon := Nonexplosion.ae_tendsto_jumpTime_of_hasLaw P m b d p G n₀ ξ hnoise k
  have hclock : ∀ᵐ ω ∂P, ∀ j, 0 ≤ (ξ k ω j).2 := by
    have h := JumpHold.ae_clock_nonneg (jumpKernel (k + 2) (m k) b d p G)
    rw [← (hnoise k).map_eq] at h
    exact ae_of_ae_map (hnoise k).aemeasurable h
  filter_upwards [hnon, hclock] with ω h1 h2
  have hlog : 0 < Real.log ((k : ℝ) + 2) := Real.log_pos (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith)
  have hq : ∀ x, 0 < EventJumpHold.holdRate (eventRate (k + 2) (m k) b d p G) x :=
    fun x => EventJumpHold.holdRate_pos _ (fun _ _ => le_max_left _ _) x
  have hpath := isCadlag_path (T := T) hq h2 h1 hlog
  refine isCadlag_of_factor (fun t : Set.Icc (0 : ℝ) T => B k ω t) _ hpath ?_
  intro s t hst
  ext x
  rw [hinterpolation, hinterpolation]
  simp only [populationPath]
  rw [hst]

end CadlagPath

end WantedExt.Biology.HamiltonJacobiLimitWanted
