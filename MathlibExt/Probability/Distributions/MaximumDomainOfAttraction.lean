/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HellySelection
public import Mathlib.Probability.CDF
public import Mathlib.Data.PNat.Basic
import MathlibExt.Probability.Quantile
import MathlibExt.Probability.CdfContinuityPoints
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Domains of attraction for normalized sample maxima -/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace WantedExt.Probability

private lemma dirac_val (c y : ℝ) : cdf (Measure.dirac c) y = if c ≤ y then 1 else 0 := by
  rw [cdf_eq_real, Measure.dirac_real_apply]; by_cases h : c ≤ y <;> simp [indicator, h]

-- The half-quantile separates the continuity points of a {0,1}-valued CDF. Right continuity
-- determines the CDF at the separating point too, even if there is a jump there.
private lemma interior_continuity_point (H : StieltjesFunction ℝ) (hH : IsDistributionFunction H)
    (hnt : ∀ c : ℝ, H ≠ cdf (Measure.dirac c)) :
    ∃ x, ContinuousAt (↑H) x ∧ H x ∈ Ioo (0 : ℝ) 1 := by
  have : IsProbabilityMeasure H.measure := H.isProbabilityMeasure hH.1 hH.2
  have law := cdf_measure_stieltjesFunction H hH.1 hH.2
  let c := cdfQuantile H.measure (1 / 2)
  have med (z : ℝ) : c ≤ z ↔ 1 / 2 ≤ H z := by
    rw [← law]; exact cdfQuantile_le_iff _ (by constructor <;> norm_num)
  have dense := MathlibExt.Probability.CdfContinuityPoints.dense_cdf_continuityPoints H.measure
  rw [law] at dense
  by_contra! bad
  have bin (z : ℝ) (hz : ContinuousAt (↑H) z) : H z = 0 ∨ H z = 1 := by
    by_cases h : 0 < H z
    · exact Or.inr (le_antisymm (hH.le_one z) (le_of_not_gt fun h' ↦ bad z hz ⟨h, h'⟩))
    · exact Or.inl (le_antisymm (not_lt.mp h) (hH.nonneg z))
  apply hnt c; ext z; rw [dirac_val]; split_ifs with h
  · apply le_antisymm (hH.le_one z); rw [← H.iInf_Ioi_eq z]
    apply le_ciInf; intro t
    obtain ⟨y, hy, hzy, hyt⟩ := dense.exists_between t.property
    have hypos := (med y).mp (h.trans hzy.le)
    have hyone := (bin y hy).resolve_left (by intro he; rw [he] at hypos; norm_num at hypos)
    exact hyone ▸ H.mono hyt.le
  · obtain ⟨y, hy, hzy, hyc⟩ := dense.exists_between (lt_of_not_ge h)
    have hylo := lt_of_not_ge (mt (med y).mpr hyc.not_ge)
    have hyzero := (bin y hy).resolve_right (by intro he; rw [he] at hylo; norm_num at hylo)
    exact le_antisymm (hyzero ▸ H.mono hzy.le) (hH.nonneg z)

private abbrev powerLimit (F H : StieltjesFunction ℝ) (a b : ℕ+ → ℝ) :=
  ∀ x : ℝ, ContinuousAt (↑H) x →
    Tendsto (fun n : ℕ+ ↦ F (b n + a n * x) ^ (n : ℕ)) atTop (𝓝 (H x))

private lemma not_dirac_of_powerLimit {F H : StieltjesFunction ℝ} (hH : IsDistributionFunction H)
    (hnt : ∀ c : ℝ, H ≠ cdf (Measure.dirac c)) {a b : ℕ+ → ℝ} (h : powerLimit F H a b) :
    ∀ c : ℝ, F ≠ cdf (Measure.dirac c) := by
  obtain ⟨x, hc, hlo, hhi⟩ := interior_continuity_point H hH hnt
  rintro c rfl
  obtain ⟨n, hn, hn'⟩ := (((h x hc).eventually_const_lt hlo).and
    ((h x hc).eventually_lt_const hhi)).exists
  rw [dirac_val] at hn hn'; split_ifs at hn hn' <;> simp_all [zero_pow n.ne_zero]

/-- **Maximum domain of attraction.** For a nondegenerate distribution function $H$, the
maximum domain of attraction consists of the distribution functions $F$ for which there are
sequences $a_n>0$ and $b_n$ such that $F(b_n+a_n x)^n\to H(x)$ at every continuity point of
$H$. Nondegenerate means that $H$ is not the CDF of any point mass.

Sources:
- *QRM Tutorial*, *Extreme value theory*,
  [§5.1.1, slides 3–4, Definition 5.1](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=3),
  defines the nondegenerate limit of normalized i.i.d. maxima in the continuous-parent setting.
  The formulation without continuity of the parent CDF and its tail criterion are proved here.
- R. A. Davis, *Extreme Value Theory in Time Series Analysis* (2008),
  [slide 5](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=3), gives the CDF power limit with positive scale and centering. -/
public noncomputable def maximumDomainOfAttraction (H : StieltjesFunction ℝ)
    (hH : IsDistributionFunction H)
    (hH_nondegenerate : ∀ c : ℝ, H ≠ cdf (Measure.dirac c)) :
    {D : Set (StieltjesFunction ℝ) //
      ∀ F : StieltjesFunction ℝ, F ∈ D ↔
        IsDistributionFunction F ∧
        ∃ a b : ℕ+ → ℝ, (∀ n, 0 < a n) ∧
          ∀ x : ℝ, ContinuousAt (↑H) x →
            Tendsto (fun n : ℕ+ => F (b n + a n * x) ^ (n : ℕ)) atTop (𝓝 (H x))} := by
  refine ⟨{F | IsDistributionFunction F ∧ (∀ c : ℝ, F ≠ cdf (Measure.dirac c)) ∧
    ∃ a b, (∀ n, 0 < a n) ∧ powerLimit F H a b}, fun F ↦ ?_⟩
  constructor
  · exact fun ⟨hF, _, hw⟩ ↦ ⟨hF, hw⟩
  · rintro ⟨hF, a, b, ha, hw⟩
    exact ⟨hF, not_dirac_of_powerLimit hH hH_nondegenerate hw, a, b, ha, hw⟩

/-- **Maxima of point masses have no nondegenerate limit.**
No point-mass distribution function lies in the maximum domain of attraction of a
nondegenerate distribution function $H$.

Source: *QRM Tutorial*, *Extreme value theory*,
[§5.1.1, slides 3–4, Definition 5.1](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=3),
requires the limit CDF to be nondegenerate. The exclusion of point-mass parents is derived here. -/
public theorem dirac_notMem_maximumDomainOfAttraction (H : StieltjesFunction ℝ)
    (hH : IsDistributionFunction H) (hn : ∀ c : ℝ, H ≠ cdf (Measure.dirac c)) (c : ℝ) :
    cdf (Measure.dirac c) ∉ (maximumDomainOfAttraction H hH hn).val :=
  fun h ↦ h.2.1 c rfl

/-- **Power limits and scaled tails for nonnegative sequences.** For $u_n\ge0$ and $v>0$,
$u_n^n\to v$ exactly when $n(1-u_n)\to-\log v$. For $v=0$, the equivalent condition is
$n(1-u_n)\to+\infty$.

Source: M. R. Leadbetter and H. Rootzén, *Extremal Theory for Stochastic Processes* (1987),
[§1.2, Lemma 1.2.2, (1.2.2)–(1.2.3), p. 5](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1987/preprint_1987_-_no_5_leadbetter__m.r.__rootz_n__holger_-_extremal_theory_for_stochastic_processes.pdf#page=8),
for $u_n=F(t_n)$ and limits $e^{-\tau}$ with $0\le\tau\le\infty$. The scalar extension
to nonnegative sequences not bounded by one, including positive limits above one, is proved here. -/
public theorem power_iff_exceedances {u : ℕ+ → ℝ} (hu : ∀ n, 0 ≤ u n) {v : ℝ}
    (hv : 0 ≤ v) :
    Tendsto (fun n : ℕ+ ↦ u n ^ (n : ℕ)) atTop (𝓝 v) ↔
      if v = 0 then Tendsto (fun n : ℕ+ ↦ (n : ℝ) * (1 - u n)) atTop atTop
      else Tendsto (fun n : ℕ+ ↦ (n : ℝ) * (1 - u n)) atTop (𝓝 (-log v)) := by
  let w := fun n : ℕ+ ↦ (n : ℝ) * (1 - u n)
  let B := fun (c : ℝ) (n : ℕ+) ↦ 1 - c / (n : ℝ)
  have hn (n : ℕ+) : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have htop : Tendsto (fun n : ℕ+ ↦ (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  -- Compare with powers of 1 - c/n on either side of the desired exceedance count.
  have limit (c : ℝ) : Tendsto (fun n : ℕ+ ↦ B c n ^ (n : ℕ)) atTop (𝓝 (exp (-c))) := by
    simpa [B, Function.comp_def, neg_div, sub_eq_add_neg] using
      (tendsto_one_add_div_pow_exp (-c)).comp tendsto_PNat_val_atTop_atTop
  have below (c : ℝ) (h : Tendsto (fun n : ℕ+ ↦ u n ^ (n : ℕ)) atTop (𝓝 v)) (hc : v < exp (-c)) :
      ∀ᶠ n in atTop, c < w n := by
    filter_upwards [h.eventually_lt (limit c) hc, htop.eventually_gt_atTop c] with n e hnc
    have hb : 0 < B c n := sub_pos.mpr ((div_lt_one (hn n)).mpr hnc)
    have hlt := lt_of_pow_lt_pow_left₀ (n : ℕ) hb.le e
    dsimp only [w]; rw [mul_comm (n : ℝ)]
    exact (div_lt_iff₀ (hn n)).mp (by dsimp [B] at hlt; linarith)
  have above (c : ℝ) (h : Tendsto (fun n : ℕ+ ↦ u n ^ (n : ℕ)) atTop (𝓝 v)) (hc : exp (-c) < v) :
      ∀ᶠ n in atTop, w n < c := by
    filter_upwards [(limit c).eventually_lt h hc] with n e
    have hlt := lt_of_pow_lt_pow_left₀ (n : ℕ) (hu n) e
    dsimp only [w]; rw [mul_comm (n : ℝ)]
    exact (lt_div_iff₀ (hn n)).mp (by dsimp [B] at hlt; linarith)
  split_ifs with hz
  · subst v; constructor
    · intro h; apply tendsto_atTop.mpr; intro c; exact (below c h (exp_pos _)).mono fun _ ↦ le_of_lt
    · intro hw; apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_exp_neg_atTop_nhds_zero.comp hw) (fun n ↦ pow_nonneg (hu n) _)
      intro n; change u n ^ (n : ℕ) ≤ exp (-(w n))
      rw [show -(w n) = (n : ℝ) * (-(1 - u n)) by dsimp [w]; ring, exp_nat_mul]
      exact pow_le_pow_left₀ (hu n) (by linarith [one_sub_le_exp_neg (1 - u n)]) _
  · have ev := exp_log (lt_of_le_of_ne hv (Ne.symm hz))
    constructor
    · intro h; apply tendsto_order.mpr; constructor <;> intro c hc
      · apply below c h; rw [← ev]; exact exp_lt_exp.mpr (by linarith)
      · apply above c h; rw [← ev]; exact exp_lt_exp.mpr (by linarith)
    · intro hw
      have e : Tendsto (fun n : ℕ ↦ (n : ℝ) * (u n.toPNat' - 1)) atTop (𝓝 (log v)) := by
        apply PNat.tendsto_comp_val_iff.mp
        convert hw.neg using 1
        · funext n; rw [PNat.coe_toPNat']; ring
        · simp
      simpa [Function.comp_def, PNat.coe_toPNat', ev] using
        (tendsto_one_add_pow_exp_of_tendsto e).comp tendsto_PNat_val_atTop_atTop

/-- **Power and tail limits for fixed normalizers.** Fix CDFs $F,H$ and real sequences $a_n,b_n$.
At every continuity point $x$ of $H$, the powers $F(b_n+a_nx)^n$ converge to $H(x)$ if and
only if the tails $n(1-F(b_n+a_nx))$ converge to $-\log H(x)$ where $H(x)>0$ and to
$+\infty$ where $H(x)=0$. Both conditions use the same sequences. For normalized sample
maxima the scales are positive; the equivalence of the two limits does not need this sign.

Source: M. R. Leadbetter and H. Rootzén, *Extremal Theory for Stochastic Processes* (1987),
[§1.2, Lemma 1.2.2 and the following paragraph, pp. 5–6](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1987/preprint_1987_-_no_5_leadbetter__m.r.__rootz_n__holger_-_extremal_theory_for_stochastic_processes.pdf#page=8),
for the tail criterion including $\tau=\infty$ and its specialization to affine cutoffs.
Allowing unrestricted signs for $a_n$ in the CDF equivalence is derived here. -/
public theorem fixed_normalizers_power_iff_tail (F H : StieltjesFunction ℝ)
    (hF : IsDistributionFunction F) (hH : IsDistributionFunction H) (a b : ℕ+ → ℝ) :
    (∀ x : ℝ, ContinuousAt (↑H) x →
      Tendsto (fun n : ℕ+ ↦ F (b n + a n * x) ^ (n : ℕ)) atTop (𝓝 (H x))) ↔
      ∀ x : ℝ, ContinuousAt (↑H) x →
        let w := fun n : ℕ+ ↦ (n : ℝ) * (1 - F (b n + a n * x))
        if H x = 0 then Tendsto w atTop atTop else Tendsto w atTop (𝓝 (-log (H x))) := by
  apply forall_congr'; intro x; apply forall_congr'; intro _
  exact power_iff_exceedances (fun _ ↦ hF.nonneg _) (hH.nonneg x)

/-- **Exceedance criterion for a maximum domain of attraction.** Let $H$ be a nondegenerate
CDF. A CDF $F$ is in its maximum domain of attraction exactly when, for some common location
and positive scale sequences, the expected number $n(1-F(b_n+a_n x))$ of exceedances in $n$
i.i.d. draws tends to $-\log H(x)$ at each continuity point where $H(x)>0$, and tends to
infinity at each continuity point where $H(x)=0$.

Sources:
- R. A. Davis, *Extreme Value Theory in Time Series Analysis* (2008),
  [slide 5](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=3), for the equivalence of the power and tail limits.
- M. R. Leadbetter and H. Rootzén, *Extremal Theory for Stochastic Processes* (1987),
  [§1.2, Lemma 1.2.2 and the following paragraph, pp. 5–6](https://www.math.ku.dk/bibliotek/arkivet/preprints-fra-ims/1987/preprint_1987_-_no_5_leadbetter__m.r.__rootz_n__holger_-_extremal_theory_for_stochastic_processes.pdf#page=8),
  for the criterion with $0\le\tau\le\infty$ and affine cutoffs. The case $H(x)=0$ is
  $\tau=\infty$. Here the criterion is stated at the continuity points of $H$. -/
public theorem mem_maximumDomainOfAttraction_iff_exceedances (H : StieltjesFunction ℝ)
    (hH : IsDistributionFunction H) (hn : ∀ c : ℝ, H ≠ cdf (Measure.dirac c))
    (F : StieltjesFunction ℝ) (hF : IsDistributionFunction F) :
    F ∈ (maximumDomainOfAttraction H hH hn).val ↔ ∃ a b : ℕ+ → ℝ, (∀ n, 0 < a n) ∧
      ∀ x : ℝ, ContinuousAt (↑H) x →
        let w := fun n : ℕ+ ↦ (n : ℝ) * (1 - F (b n + a n * x))
        if H x = 0 then Tendsto w atTop atTop else Tendsto w atTop (𝓝 (-log (H x))) := by
  rw [(maximumDomainOfAttraction H hH hn).property F, and_iff_right hF]
  apply exists_congr; intro a; apply exists_congr; intro b
  exact and_congr_right fun _ ↦ fixed_normalizers_power_iff_tail F H hF hH a b

end WantedExt.Probability
