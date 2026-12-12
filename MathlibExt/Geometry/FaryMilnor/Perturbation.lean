/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.Defs

/-!
# Small `C¹` perturbations of an isotopy of closed curves

A family of `2π`-periodic `C¹` curves that is uniformly `C¹`-close to a `C¹` isotopy of closed
curves consists of regular curves injective on `[0, 2π)`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor

namespace Perturbation

/-- The period `2π` of a parametrised knot is positive. -/
theorem period_pos : 0 < period := by
  unfold period; positivity

/-- The derivative of a `2π`-periodic function is `2π`-periodic. -/
theorem deriv_periodic_of_periodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Function.Periodic f period) :
    Function.Periodic (deriv f) period := by
  intro t
  rw [← deriv_comp_add_const, show (fun x => f (x + period)) = f from funext hf]

end Perturbation

open Perturbation

/-- A lower bound on the speed of a `C¹` isotopy of closed curves. -/
private lemma exists_speed_lower_bound {H : ℝ → ℝ → Space} (hH : IsC1KnotIsotopy H) :
    ∃ m > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, m ≤ ‖deriv (fun t => H t s) t‖ := by
  have hK : IsCompact (Icc (0 : ℝ) period ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (fun p : ℝ × ℝ => ‖deriv (fun t => H t p.2) p.1‖)
      (Icc (0 : ℝ) period ×ˢ Icc (0 : ℝ) 1) :=
    hH.continuousOn_deriv.norm.mono (prod_mono (subset_univ _) le_rfl)
  obtain ⟨m, hm0, hm⟩ := hK.exists_forall_le' hc (a := 0) fun p hp =>
    norm_pos_iff.mpr (hH.regular p.2 hp.2 p.1)
  refine ⟨m, hm0, fun s hs t => ?_⟩
  obtain ⟨y, hy, hyt⟩ :=
    (deriv_periodic_of_periodic (hH.periodic s hs)).exists_mem_Ico₀ period_pos t
  rw [hyt]
  exact hm (y, s) ⟨Ico_subset_Icc_self hy, hs⟩

/-- Uniform continuity in `t` of the velocity of a `C¹` isotopy of closed curves. -/
private lemma exists_deriv_uniform {H : ℝ → ℝ → Space} (hH : IsC1KnotIsotopy H) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, η ≤ period ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t τ, |τ - t| ≤ η →
      ‖deriv (fun t => H t s) τ - deriv (fun t => H t s) t‖ < ε := by
  have hK : IsCompact (Icc (-period) (2 * period) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hu := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous
    (hH.continuousOn_deriv.mono (prod_mono (subset_univ _) le_rfl))) ε hε
  obtain ⟨η₀, hη₀, hη⟩ := hu
  have hp := period_pos
  refine ⟨min η₀ period / 2, by positivity, by linarith [min_le_right η₀ period], ?_⟩
  intro s hs t τ hτ
  have hle1 : min η₀ period / 2 < η₀ := by linarith [min_le_left η₀ period]
  have hle2 : min η₀ period / 2 ≤ period / 2 := by linarith [min_le_right η₀ period]
  set n := toIcoDiv hp 0 t
  have hper := deriv_periodic_of_periodic (hH.periodic s hs)
  have hy : t - n • period ∈ Ico 0 (0 + period) := toIcoMod_mem_Ico hp 0 t
  rw [← hper.sub_zsmul_eq n (x := τ), ← hper.sub_zsmul_eq n (x := t)]
  have habs : |(τ - n • period) - (t - n • period)| = |τ - t| := by ring_nf
  have hab := abs_le.mp hτ
  have h := hη (τ - n • period, s) ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, hs⟩
    (t - n • period, s) ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, hs⟩ (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, habs]
      simp only [abs_nonneg, sup_of_le_left]; linarith)
  rwa [dist_eq_norm] at h

/-- Distinct parameters at circle distance at least `η` give points of a `C¹` isotopy of closed
curves at distance at least some `d > 0`. -/
private lemma exists_far_lower_bound {H : ℝ → ℝ → Space} (hH : IsC1KnotIsotopy H) {η : ℝ}
    (hη : 0 < η) : ∃ d > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) period,
      ∀ t' ∈ Icc (0 : ℝ) period, η ≤ t' - t → t' - t ≤ period - η → d ≤ ‖H t s - H t' s‖ := by
  set K : Set (ℝ × ℝ × ℝ) := (Icc 0 period ×ˢ Icc 0 period ×ˢ Icc 0 1) ∩
    {q | η ≤ q.2.1 - q.1} ∩ {q | q.2.1 - q.1 ≤ period - η}
  have hK : IsCompact K :=
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_le continuous_const (by fun_prop))).inter_right
      (isClosed_le (by fun_prop) continuous_const)
  have hmaps : ∀ f : ℝ × ℝ × ℝ → ℝ, Continuous f →
      MapsTo (fun q : ℝ × ℝ × ℝ => (f q, q.2.2)) K (univ ×ˢ Icc 0 1) :=
    fun f _ q hq => ⟨mem_univ _, hq.1.1.2.2⟩
  have hc : ContinuousOn (fun q : ℝ × ℝ × ℝ => ‖H q.1 q.2.2 - H q.2.1 q.2.2‖) K := by
    refine ((hH.continuousOn.comp (by fun_prop) (hmaps (·.1) (by fun_prop))).sub
      (hH.continuousOn.comp (by fun_prop) (hmaps (·.2.1) (by fun_prop)))).norm
  obtain ⟨d, hd0, hd⟩ := hK.exists_forall_le' hc (a := 0) (by
    rintro ⟨t, t', s⟩ ⟨⟨⟨ht, ht', hs⟩, h1⟩, h2⟩
    simp only [mem_ofPred_eq] at h1 h2
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun he => ?_)
    have hinj := hH.injOn s hs
    rcases eq_or_lt_of_le ht'.2 with h | h
    · subst h
      have h0 : H period s = H 0 s := by simpa using hH.periodic s hs 0
      have := hinj ⟨by linarith, by linarith⟩ ⟨le_rfl, period_pos⟩ (he.trans h0)
      simp only at this; linarith
    · have := hinj ⟨ht.1, by linarith⟩ ⟨ht'.1, h⟩ he
      simp only at this; linarith)
  exact ⟨d, hd0, fun s hs t ht t' ht' h1 h2 => hd (t, t', s) ⟨⟨⟨ht, ht', hs⟩, h1⟩, h2⟩⟩

/-- **Stability of embedded closed curves under `C¹` perturbation.** For a `C¹` isotopy of closed
curves `H` there is `δ > 0` such that every family `G` of `C¹`, `2π`-periodic curves with
`‖G t s - H t s‖ < δ` and `‖∂ₜG t s - ∂ₜH t s‖ < δ` for all `t` and `s ∈ [0, 1]` consists, for
`s ∈ [0, 1]`, of regular curves injective on `[0, 2π)`. -/
theorem IsC1KnotIsotopy.exists_stable {H : ℝ → ℝ → Space} (hH : IsC1KnotIsotopy H) :
    ∃ δ > 0, ∀ G : ℝ → ℝ → Space,
      (∀ s ∈ Icc (0 : ℝ) 1, ContDiff ℝ 1 (fun t => G t s)) →
      (∀ s ∈ Icc (0 : ℝ) 1, Function.Periodic (fun t => G t s) period) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ‖G t s - H t s‖ < δ) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
        ‖deriv (fun t => G t s) t - deriv (fun t => H t s) t‖ < δ) →
      ∀ s ∈ Icc (0 : ℝ) 1,
        (∀ t, deriv (fun t => G t s) t ≠ 0) ∧ InjOn (fun t => G t s) (Ico 0 period) := by
  obtain ⟨m, hm0, hm⟩ := exists_speed_lower_bound hH
  obtain ⟨η, hη0, hηp, hη⟩ := exists_deriv_uniform hH (ε := m / 4) (by positivity)
  obtain ⟨d, hd0, hd⟩ := exists_far_lower_bound hH hη0
  refine ⟨min (m / 4) (d / 4), by positivity, ?_⟩
  intro G hG1 hGper hG0 hGd s hs
  have hδm : min (m / 4) (d / 4) ≤ m / 4 := min_le_left _ _
  have hδd : min (m / 4) (d / 4) ≤ d / 4 := min_le_right _ _
  have hdiff : Differentiable ℝ (fun t => G t s) := (hG1 s hs).differentiable one_ne_zero
  set D : ℝ → Space := fun t => deriv (fun t => H t s) t with hD
  set G' : ℝ → Space := fun t => deriv (fun t => G t s) t with hG'
  have hGD : ∀ t, ‖G' t - D t‖ < m / 4 := fun t => (hGd s hs t).trans_le hδm
  refine ⟨fun t h0 => ?_, ?_⟩
  · have h1 := hGD t
    have h2 := hm s hs t
    simp only [hG', h0, zero_sub, norm_neg] at h1
    linarith
  -- nearby parameters
  have hnear : ∀ t t', t < t' → t' - t ≤ η → G t s ≠ G t' s := by
    intro t t' htt' hη'
    have hφ : ∀ x, HasDerivAt (fun x => inner ℝ (D t) (G x s)) (inner ℝ (D t) (G' x)) x := by
      intro x
      simpa using (hasDerivAt_const x (D t)).inner ℝ (hdiff x).hasDerivAt
    have hmono : StrictMonoOn (fun x => inner ℝ (D t) (G x s)) (Icc t t') := by
      refine strictMonoOn_of_deriv_pos (convex_Icc t t')
        (fun x _ => (hφ x).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(hφ x).deriv]
      have h1 : inner ℝ (D t) (G' x) = ‖D t‖ ^ 2 + inner ℝ (D t) (G' x - D t) := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
      have h2 := abs_le.mp (abs_real_inner_le_norm (D t) (G' x - D t))
      have h3 : ‖G' x - D t‖ < m / 2 := by
        have := hη s hs t x (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2])
        calc ‖G' x - D t‖ = ‖(G' x - D x) + (D x - D t)‖ := by abel_nf
          _ ≤ ‖G' x - D x‖ + ‖D x - D t‖ := norm_add_le _ _
          _ < m / 4 + m / 4 := add_lt_add (hGD x) this
          _ = m / 2 := by ring
      have h4 := hm s hs t
      have h5 : ‖D t‖ * ‖G' x - D t‖ ≤ ‖D t‖ * (m / 2) :=
        mul_le_mul_of_nonneg_left h3.le (norm_nonneg _)
      nlinarith
    intro he
    have := hmono ⟨le_rfl, htt'.le⟩ ⟨htt'.le, le_rfl⟩ htt'
    simp only [he] at this
    exact lt_irrefl _ this
  -- all pairs
  have hkey : ∀ t ∈ Ico (0 : ℝ) period, ∀ t' ∈ Ico (0 : ℝ) period, t < t' → G t s ≠ G t' s := by
    intro t ht t' ht' htt'
    by_cases h1 : t' - t ≤ η
    · exact hnear t t' htt' h1
    by_cases h2 : period - η ≤ t' - t
    · intro he
      have hper : G (t + period) s = G t s := hGper s hs t
      exact hnear t' (t + period) (by linarith [ht'.2, ht.1]) (by linarith)
        (he.symm.trans hper.symm)
    · push Not at h1 h2
      intro he
      have hdist := hd s hs t (Ico_subset_Icc_self ht) t' (Ico_subset_Icc_self ht') h1.le h2.le
      have ha := (hG0 s hs t).trans_le hδd
      have hb := (hG0 s hs t').trans_le hδd
      have : ‖H t s - H t' s‖ ≤ ‖G t s - H t s‖ + ‖G t' s - H t' s‖ := by
        calc ‖H t s - H t' s‖ = ‖-(G t s - H t s) + (G t' s - H t' s)‖ := by
              rw [he]; abel_nf
          _ ≤ ‖-(G t s - H t s)‖ + ‖G t' s - H t' s‖ := norm_add_le _ _
          _ = _ := by rw [norm_neg]
      linarith
  intro a ha b hb hab
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab (hkey a ha b hb h)
  · exact h
  · exact absurd hab.symm (hkey b hb a ha h)

end MathlibExt.Geometry.FaryMilnor
