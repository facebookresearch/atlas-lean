/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionGrid
public import MathlibExt.Probability.Process.ReactionLatticeSteps
public import MathlibExt.Probability.Process.ReactionPathTimeChange
import Mathlib.Tactic.Linarith

/-! # Grid convergence and bounded-test measurability for lattice paths -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal Topology

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

open ReactionGrid

private noncomputable def lag (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

private lemma lag_pos (n : ℕ) : 0 < lag n := by unfold lag; positivity

private lemma tendsto_lag : Tendsto (fun n ↦ (lag n : ℝ)) atTop (𝓝 0) := by
  simpa only [lag, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma eventually_lag_lt (c : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n in atTop, c * (lag n : ℝ) < b := by
  have h : Tendsto (fun n ↦ c * (lag n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := c)).mul tendsto_lag
  exact h.eventually (eventually_lt_nhds hb)

private lemma continuousAt_zero {d : ℕ} (x : ReactionPath d) : ContinuousAt x.toFun 0 := by
  have h := (isRightContinuous_iff_continuousWithinAt_Ici.mp x.cadlag.isRightContinuous) 0
  have he : Ici (0 : ℝ≥0) = univ := by ext t; simp
  rwa [he, continuousWithinAt_univ] at h

private lemma exact_retiming_on_horizon {d : ℕ} (x : ReactionPath d)
    (hZ : ∀ t, x t ∈ range (integerVector d)) (T : ℝ≥0)
    (hc : ContinuousAt x.toFun T) : ∀ᶠ n in atTop,
      ∃ γ : Icc (0 : ℝ≥0) T ≃o Icc 0 T,
        (∀ t, |((γ t : ℝ≥0) : ℝ) - ((t : ℝ≥0) : ℝ)| ≤ (lag n : ℝ)) ∧
        (∀ t, approximation n x (γ t) = x t) := by
  let J := {t ∈ Icc (0 : ℝ≥0) T | ¬ ContinuousAt x.toFun t}
  let _ : Finite J := (finite_discontinuities_on_Icc x hZ T).to_subtype
  let u (j : J) : ℝ≥0 := j.val
  have hu (j : J) : 0 < u j ∧ u j < T := by
    have h₀ : u j ≠ 0 := by
      intro he
      apply j.2.2
      change ContinuousAt x.toFun (u j)
      rw [he]
      exact continuousAt_zero x
    have h₁ : u j ≠ T := by
      intro he
      apply j.2.2
      change ContinuousAt x.toFun (u j)
      rwa [he]
    exact ⟨lt_of_le_of_ne zero_le (Ne.symm h₀), lt_of_le_of_ne j.2.1.2 h₁⟩
  have hcap : ∀ᶠ n : ℕ in atTop, T ≤ (n : ℝ≥0) + 1 :=
    ((tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ≥0))) T).mono
      fun _ hn ↦ hn.trans (le_add_of_nonneg_right zero_le)
  have hmargin : ∀ᶠ n in atTop, ∀ j : J,
      3 * (lag n : ℝ) < (u j : ℝ) ∧ 3 * (lag n : ℝ) < (T : ℝ) - (u j : ℝ) := by
    refine (finite_univ.eventually_all.mpr ?_).mono (fun _ h j ↦ h j (mem_univ _))
    intro j _
    exact (eventually_lag_lt 3 (NNReal.coe_pos.mpr (hu j).1)).and
      (eventually_lag_lt 3 (sub_pos.mpr (NNReal.coe_lt_coe.mpr (hu j).2)))
  have hgap : ∀ᶠ n in atTop, ∀ i j : J, i ≠ j →
      6 * (lag n : ℝ) < |(u i : ℝ) - (u j : ℝ)| := by
    have he : ∀ᶠ n in atTop, ∀ p : J × J, p.1 ≠ p.2 →
        6 * (lag n : ℝ) < |(u p.1 : ℝ) - (u p.2 : ℝ)| := by
      refine (finite_univ.eventually_all.mpr ?_).mono (fun _ h p ↦ h p (mem_univ _))
      intro p _
      by_cases h : p.1 = p.2
      · exact Eventually.of_forall fun _ hn ↦ (hn h).elim
      · have hs : (u p.1 : ℝ) ≠ (u p.2 : ℝ) :=
          fun he ↦ h (Subtype.ext (NNReal.coe_injective he))
        exact (eventually_lag_lt 6 (abs_pos.mpr (sub_ne_zero.mpr hs))).mono (fun _ h' _ ↦ h')
    exact he.mono (fun _ h a b hab ↦ h (a, b) hab)
  filter_upwards [hcap, hmargin, hgap] with n hn hm hg
  let e := lag n
  have hE : 0 < (e : ℝ) := NNReal.coe_pos.mpr (lag_pos n)
  let a (j : J) : ℝ≥0 := u j - 2 * e
  let b (j : J) : ℝ≥0 := u j + 2 * e
  let v (j : J) := knot n (u j)
  have ha (j : J) : (a j : ℝ) = (u j : ℝ) - 2 * (e : ℝ) := by
    have he : (2 : ℝ≥0) * e ≤ u j := by
      apply NNReal.coe_le_coe.mp
      push_cast
      linarith only [(hm j).1, hE]
    exact (NNReal.coe_sub he).trans (by push_cast; rfl)
  have hb (j : J) : (b j : ℝ) = (u j : ℝ) + 2 * (e : ℝ) := by
    change ((u j + 2 * e : ℝ≥0) : ℝ) = _
    push_cast
    rfl
  have hv₁ (j : J) : (u j : ℝ) ≤ (v j : ℝ) := NNReal.coe_le_coe.mpr (le_knot n _)
  have hv₂ (j : J) : (v j : ℝ) < (u j : ℝ) + (e : ℝ) := by
    rw [← NNReal.coe_add]
    exact NNReal.coe_lt_coe.mpr (knot_lt_add_mesh n (u j))
  have hu' (j : J) : u j ∈ Ioo (a j) (b j) := by
    constructor <;> apply NNReal.coe_lt_coe.mp
    · rw [ha]
      linarith only [hE]
    · rw [hb]
      linarith only [hE]
  have hv' (j : J) : v j ∈ Ioo (a j) (b j) := by
    constructor <;> apply NNReal.coe_lt_coe.mp
    · rw [ha]
      linarith only [hE, hv₁ j]
    · rw [hb]
      linarith only [hE, hv₂ j]
  have hbT (j : J) : b j ≤ T := by
    apply NNReal.coe_le_coe.mp
    rw [hb]
    linarith only [(hm j).2, hE]
  have hdis : Pairwise fun i j : J ↦ Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)) := by
    intro i j hij
    refine disjoint_left.mpr fun t ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ ↦ ?_
    have h₁' := NNReal.coe_lt_coe.mpr h₁
    have h₂' := NNReal.coe_lt_coe.mpr h₂
    have h₃' := NNReal.coe_lt_coe.mpr h₃
    have h₄' := NNReal.coe_lt_coe.mpr h₄
    rw [ha] at h₁' h₃'
    rw [hb] at h₂' h₄'
    have hbound := hg i j hij
    by_cases h : (u i : ℝ) ≤ (u j : ℝ)
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hbound
      linarith only [hbound, h₂', h₃', hE]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))] at hbound
      linarith only [hbound, h₁', h₄', hE]
  have hcmp (j : J) {p q : ℝ≥0}
      (hp : (u j : ℝ) - 3 * (e : ℝ) < p) (hp' : p ≤ b j)
      (hq : (u j : ℝ) - 3 * (e : ℝ) < q) (hq' : q ≤ b j)
      (hside : p < u j ↔ q < u j) : x p = x q := by
    have harg (p q : ℝ≥0) (h₁ : (u j : ℝ) - 3 * (e : ℝ) < p) (h₂ : q ≤ b j)
        (hpq : p ≤ q) (hs : p < u j → q < u j) : x q = x p := by
      apply lattice_path_eq_of_no_discontinuity x hZ hpq
      intro t ht
      by_contra hnc
      let i : J := ⟨t, ⟨zero_le, ht.2.trans (h₂.trans (hbT j))⟩, hnc⟩
      have he : i = j := by
        by_contra hnij
        have h := hg i j hnij
        have hd₁ := NNReal.coe_lt_coe.mpr ht.1
        have hd₂ := NNReal.coe_le_coe.mpr (ht.2.trans h₂)
        rw [hb] at hd₂
        change 6 * (e : ℝ) < |(t : ℝ) - (u j : ℝ)| at h
        by_cases hr : t ≤ u j
        · rw [abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hr))] at h
          linarith only [h, hd₁, h₁, hE]
        · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (le_of_not_ge hr)))] at h
          linarith only [h, hd₂, hE]
      have htj : t = u j := congrArg Subtype.val he
      exact (hs (htj ▸ ht.1)).not_ge (htj ▸ ht.2)
    rcases le_total p q with hpq | hqp
    · exact (harg p q hp hq' hpq hside.mp).symm
    · exact harg q p hq hp' hqp hside.mpr
  have hform (j : J) (t : ℝ≥0) (ht : (u j : ℝ) - 3 * (e : ℝ) < t) (ht' : t ≤ b j) :
      x t = if t < u j then x (a j) else x (u j) := by
    by_cases h : t < u j
    · rw [ite_eq_left h]
      refine hcmp j ht ht' ?_ ((hu' j).1.le.trans (hu' j).2.le) (iff_of_true h (hu' j).1)
      rw [ha]
      linarith only [hE]
    · rw [ite_eq_right h]
      refine hcmp j ht ht' ?_ (hu' j).2.le (iff_of_false h (lt_irrefl _))
      linarith only [hE]
  refine ReactionPathTimeChange.exists_retime_of_matching_single_jumps hE.le
    a b u v (fun j ↦ x (a j)) (fun j ↦ x (u j)) x.toFun (approximation n x).toFun
    hu' hv' hbT hdis (fun j ↦ ?_) (fun j t ht ↦ ?_) (fun j t ht ↦ ?_) ?_
  · rw [abs_of_nonneg (sub_nonneg.mpr (hv₁ j))]
    linarith only [hv₂ j]
  · have h := NNReal.coe_lt_coe.mpr ht.1
    rw [ha] at h
    exact hform j t (by linarith only [h, hE]) ht.2.le
  · have ht₁ : t ≤ (n : ℝ≥0) + 1 := ht.2.le.trans ((hbT j).trans hn)
    have hlag : (t : ℝ) < (sample n t : ℝ) + (e : ℝ) := by
      rw [← NNReal.coe_add]
      exact NNReal.coe_lt_coe.mpr (lt_sample_add_mesh n ht₁)
    have hl := NNReal.coe_lt_coe.mpr ht.1
    rw [ha] at hl
    have hbefore : sample n t < u j ↔ t < v j :=
      not_le.symm.trans ((not_congr (le_sample_iff_knot_le n (u j) ht₁)).trans not_le)
    change x (sample n t) = _
    rw [hform j _ (by linarith only [hlag, hl]) ((sample_le n t).trans ht.2.le)]
    by_cases h : t < v j
    · exact (ite_eq_left (hbefore.mpr h)).trans (ite_eq_left h).symm
    · exact (ite_eq_right (fun he ↦ h (hbefore.mp he))).trans (ite_eq_right h).symm
  · intro t ht hout
    change x t = x (sample n t)
    apply lattice_path_eq_of_no_discontinuity x hZ (sample_le n t)
    intro w hw
    by_contra hnc
    let j : J := ⟨w, ⟨zero_le, hw.2.trans ht.2⟩, hnc⟩
    apply hout j
    have h₁ : (t : ℝ) < (sample n t : ℝ) + (e : ℝ) := by
      rw [← NNReal.coe_add]
      exact NNReal.coe_lt_coe.mpr (lt_sample_add_mesh n (ht.2.trans hn))
    have h₂ := NNReal.coe_lt_coe.mpr hw.1
    have h₃ := NNReal.coe_le_coe.mpr hw.2
    constructor <;> apply NNReal.coe_lt_coe.mp
    · rw [ha]
      change (w : ℝ) - 2 * (e : ℝ) < t
      linarith only [h₃, hE]
    · rw [hb]
      change (t : ℝ) < (w : ℝ) + 2 * (e : ℝ)
      linarith only [h₁, h₂, hE]

/-- **Grid approximations of lattice-valued càdlàg paths converge in J1.** On a grid of
spacing $1/(n+1)$ up to time $n+1$, hold each sampled value until the next grid point and
hold the last value thereafter. For a càdlàg path on the integer lattice, these approximations
converge in the sequential J1 criterion.

Source: derived here by matching each jump to the next grid point on a compact horizon. -/
theorem j1Converges_grid_approximation {d : ℕ} (x : ReactionPath d)
    (hZ : ∀ t, x t ∈ range (integerVector d)) :
    J1Converges d (fun n ↦ approximation n x) x :=
  j1Converges_of_exact_retiming tendsto_lag (fun T _ hc ↦ exact_retiming_on_horizon x hZ T hc)

private lemma measurable_grid_test {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X Z : Ω → ReactionPath d} (hX : Measurable X) (hZ : Measurable Z)
    {f : ReactionPath d × ReactionPath d → ℝ} (hf : Continuous f) (n : ℕ) :
    Measurable (fun ω ↦ f (approximation n (X ω), approximation n (Z ω))) := by
  let U (ω : Ω) (j : Fin (cap n + 1)) := X ω (grid n j.val)
  let V (ω : Ω) (j : Fin (cap n + 1)) := Z ω (grid n j.val)
  have hmU : Measurable U := Measurable.of_eval fun j ↦
    (measurable_reactionPath_eval (grid n j.val)).comp hX
  have hmV : Measurable V := Measurable.of_eval fun j ↦
    (measurable_reactionPath_eval (grid n j.val)).comp hZ
  have h := hf.comp ((continuous_fromSamples (d := d) n).prodMap (continuous_fromSamples n))
  exact h.measurable.comp (hmU.prodMk hmV)

/-- **Continuous path-pair tests are measurable on the lattice support.** For two Borel
measurable càdlàg paths taking lattice values almost surely at all times, every continuous
real test of the pair is almost everywhere measurable. The topology is the product of the
component J1 topologies, not a topology requiring the same retiming of both paths.

Source: derived here by measurable finite-grid evaluations and pointwise J1 approximation. -/
theorem aemeasurable_test_of_ae_lattice_paths {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X Z : Ω → ReactionPath d} (hX : Measurable X) (hZ : Measurable Z)
    (hL : ∀ᵐ ω ∂P, (∀ t, X ω t ∈ range (integerVector d)) ∧
      (∀ t, Z ω t ∈ range (integerVector d)))
    {f : ReactionPath d × ReactionPath d → ℝ} (hf : Continuous f) :
    AEMeasurable (fun ω ↦ f (X ω, Z ω)) P := by
  apply aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n ↦ (measurable_grid_test hX hZ hf n).aemeasurable)
  filter_upwards [hL] with ω hω
  exact (hf.tendsto (X ω, Z ω)).comp
    (tendsto_pair_of_j1 (j1Converges_grid_approximation (X ω) hω.1)
      (j1Converges_grid_approximation (Z ω) hω.2))

end ProbabilityTheory.ReactionTimeChange
