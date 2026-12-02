/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
import Mathlib.Tactic.Ring
import MathlibExt.Probability.CdfContinuityPoints

/-!
# Quantiles of real probability measures

This file provides a public generalized inverse for a real cumulative
distribution function. Values outside `(0, 1)` are set to zero; they are
irrelevant for the pushforward of Lebesgue measure restricted to `[0, 1]`.

## Main results

* `ProbabilityTheory.cdfQuantile_le_iff`: the quantile function is a generalized inverse of the
  cdf on `(0, 1)`.
* `ProbabilityTheory.cdf_cdfQuantile_eq_of_mem_range`: the cdf at the quantile of a value of the
  cdf is that value.
* `ProbabilityTheory.map_cdfQuantile_restrict_Icc`: inverse transform sampling.
* `ProbabilityTheory.map_cdf_eq_volume_restrict_Icc`: the probability integral transform, for a
  continuous cdf.
* `ProbabilityTheory.continuous_cdf_of_Ioo_subset_range`: a cdf taking every value in `(0, 1)` is
  continuous.
* `ProbabilityTheory.eqOn_cdfQuantile_of_cdf_inverse`,
  `ProbabilityTheory.map_volume_restrict_Icc_eq_of_cdf_inverse`: when the cdf maps an open set
  bijectively onto `(0, 1)`, its inverse is the quantile function there, and it carries the uniform
  law on `[0, 1]` to the measure.

## References

* S. Boisgérault, T. Romary, E. Chautru and P. Bernard, *Calcul Différentiel, Intégral et
  Stochastique* (CDIS), Mines Paris, chapter Probabilités V, "Méthode d'inversion" and its
  appendix, <https://github.com/boisgera/CDIS> at commit `afa15a2`. The course's titles are
  licensed under CC BY-NC-SA 4.0.

`cdf_cdfQuantile_eq_of_mem_range` is adapted from `CDIS.apply_genInv_of_mem_range`,
`map_cdf_eq_volume_restrict_Icc` generalizes `CDIS.IsCdfBijection.map_cdf`, and
`eqOn_cdfQuantile_of_cdf_inverse` and `map_volume_restrict_Icc_eq_of_cdf_inverse` restate
`CDIS.IsCdfBijection.genInv_eq` and `CDIS.IsCdfBijection.hasLaw_comp` without the structure
`CDIS.IsCdfBijection`, all in the archived `Atlas/CDISProbability/Code/ChapterV/Inversion.lean` at
revision `58bec24aac8a` (see `docs/provenance/cdis-probability-migration.md`).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set
open scoped Topology

/-- **Quantile function of a real measure.** Let $\mu$ be a measure on $\mathbb{R}$ and let $F_\mu$
be Mathlib's cumulative distribution function of $\mu$ (`ProbabilityTheory.cdf μ`). It equals
$x \mapsto \mu((-\infty, x])$ when $\mu$ is a probability measure; for any other measure it is
still monotone, right-continuous, valued in $[0, 1]$, with limits $0$ at $-\infty$ and $1$ at
$+\infty$, but in general not $x \mapsto \mu((-\infty, x])$. The quantile function of $\mu$, the
generalized inverse of $F_\mu$, is the function
$Q_\mu : \mathbb{R} \to \mathbb{R}$ given by
$Q_\mu(u) = \inf \lbrace x \in \mathbb{R} : u \le F_\mu(x) \rbrace$ for $u \in (0, 1)$ and
$Q_\mu(u) = 0$ for $u \notin (0, 1)$. -/
noncomputable def cdfQuantile (μ : Measure ℝ) (u : ℝ) : ℝ :=
  if u ∈ Ioo (0 : ℝ) 1 then sInf {x : ℝ | u ≤ cdf μ x} else 0

private theorem cdfQuantile_set_nonempty (μ : Measure ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : {x : ℝ | u ≤ cdf μ x}.Nonempty := by
  have hev : ∀ᶠ x in Filter.atTop, u < cdf μ x :=
    Filter.Tendsto.eventually_const_lt hu.2 (tendsto_cdf_atTop μ)
  obtain ⟨x, hx⟩ := hev.exists
  exact ⟨x, hx.le⟩

private theorem cdfQuantile_set_bddBelow (μ : Measure ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : BddBelow {x : ℝ | u ≤ cdf μ x} := by
  have hev : ∀ᶠ x in Filter.atBot, cdf μ x < u :=
    Filter.Tendsto.eventually_lt_const hu.1 (tendsto_cdf_atBot μ)
  rw [Filter.eventually_atBot] at hev
  obtain ⟨x₀, hx₀⟩ := hev
  refine ⟨x₀, fun x hx ↦ ?_⟩
  by_contra h
  have hlt : x < x₀ := lt_of_not_ge h
  exact (not_lt_of_ge hx) (hx₀ x hlt.le)

/-- **The cdf at the quantile is at least the level.** Let $\mu$ be a measure on $\mathbb{R}$ with
cumulative distribution function $F_\mu$ in Mathlib's sense (`ProbabilityTheory.cdf μ`, equal to
$x \mapsto \mu((-\infty, x])$ for a probability measure) and quantile function $Q_\mu$. For every
$u \in (0, 1)$, $u \le F_\mu(Q_\mu(u))$. -/
theorem cdfQuantile_mem (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    u ≤ cdf μ (cdfQuantile μ u) := by
  have hne := cdfQuantile_set_nonempty μ hu
  have habove : ∀ x : ℝ, sInf {t : ℝ | u ≤ cdf μ t} < x → u ≤ cdf μ x := by
    intro x hx
    obtain ⟨t, ht, htx⟩ := exists_lt_of_csInf_lt hne hx
    exact ht.trans (monotone_cdf μ htx.le)
  have hright : Filter.Tendsto (cdf μ)
      (nhdsWithin (sInf {t : ℝ | u ≤ cdf μ t})
        (Ioi (sInf {t : ℝ | u ≤ cdf μ t})))
      (𝓝 (cdf μ (sInf {t : ℝ | u ≤ cdf μ t}))) := by
    exact (cdf μ).right_continuous _ |>.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hev : ∀ᶠ x in nhdsWithin (sInf {t : ℝ | u ≤ cdf μ t})
      (Ioi (sInf {t : ℝ | u ≤ cdf μ t})), u ≤ cdf μ x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact habove x hx
  simpa only [cdfQuantile, hu, ite_true] using ge_of_tendsto hright hev

/-- **The quantile function as a generalized inverse of the cdf.** Let $\mu$ be a measure on
$\mathbb{R}$ with cumulative distribution function $F_\mu$ in Mathlib's sense
(`ProbabilityTheory.cdf μ`, equal to $x \mapsto \mu((-\infty, x])$ for a probability measure) and
quantile function $Q_\mu$. For every $u \in (0, 1)$ and every real $x$, $Q_\mu(u) \le x$ if and
only if $u \le F_\mu(x)$. -/
theorem cdfQuantile_le_iff (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {x : ℝ} : cdfQuantile μ u ≤ x ↔ u ≤ cdf μ x := by
  have hmem := cdfQuantile_mem μ hu
  have hbdd := cdfQuantile_set_bddBelow μ hu
  simp only [cdfQuantile, hu, ite_true] at hmem ⊢
  constructor
  · exact fun h ↦ hmem.trans (monotone_cdf μ h)
  · exact fun h ↦ csInf_le hbdd h

/-- The cdf at the quantile equals the level at every continuity point of the cdf. -/
theorem cdf_cdfQuantile_eq_of_continuousAt (μ : Measure ℝ) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ContinuousAt (cdf μ) (cdfQuantile μ u)) :
    cdf μ (cdfQuantile μ u) = u := by
  have hge := cdfQuantile_mem μ hu
  have hle : cdf μ (cdfQuantile μ u) ≤ u := by
    have hleft : Filter.Tendsto (cdf μ)
        (nhdsWithin (cdfQuantile μ u) (Iio (cdfQuantile μ u)))
        (nhds (cdf μ (cdfQuantile μ u))) :=
      hc.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ x in nhdsWithin (cdfQuantile μ u) (Iio (cdfQuantile μ u)),
        cdf μ x ≤ u := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      by_contra h
      have hlt : u < cdf μ x := lt_of_not_ge h
      have hle' : cdfQuantile μ u ≤ x :=
        (cdfQuantile_le_iff μ hu).mpr hlt.le
      exact (not_le_of_gt hx) hle'
    exact le_of_tendsto hleft hev
  exact le_antisymm hle hge

/-- **Quantile inversion under a continuous cdf.** When `cdf μ` is continuous, the cdf at the
generalized inverse quantile is exactly `u`. (`cdfQuantile_mem` gives `≥`; continuity rules out
`>`, since just below the quantile the cdf is `< u`.) -/
theorem cdf_cdfQuantile_eq_of_continuous (μ : Measure ℝ)
    (hcont : Continuous (cdf μ)) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    cdf μ (cdfQuantile μ u) = u :=
  cdf_cdfQuantile_eq_of_continuousAt μ hu hcont.continuousAt

/-- **Monotonicity of the quantile function.** For every measure $\mu$ on $\mathbb{R}$, the quantile
function $Q_\mu$ is monotone on $(0, 1)$: if $0 < u \le v < 1$, then $Q_\mu(u) \le Q_\mu(v)$. -/
theorem cdfQuantile_monoOn (μ : Measure ℝ) : MonotoneOn (cdfQuantile μ) (Ioo 0 1) := by
  intro u hu v hv huv
  have h1 : v ≤ cdf μ (cdfQuantile μ v) :=
    (cdfQuantile_le_iff μ hv).mp le_rfl
  exact (cdfQuantile_le_iff μ hu).mpr (huv.trans h1)

/-- **Measurability of the quantile function.** For every measure $\mu$ on $\mathbb{R}$, the
quantile function $Q_\mu : \mathbb{R} \to \mathbb{R}$ is measurable. -/
theorem measurable_cdfQuantile (μ : Measure ℝ) : Measurable (cdfQuantile μ) := by
  apply measurable_of_Iic
  intro x
  have hset : cdfQuantile μ ⁻¹' Iic x =
      (Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x)) ∪
        (if (0 : ℝ) ≤ x then (Ioo (0 : ℝ) 1)ᶜ else ∅) := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · by_cases hx : (0 : ℝ) ≤ x
      · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, hx, ite_true]
        rw [cdfQuantile_le_iff μ hu]
        simp [hu]
      · simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, hx, ite_false,
          mem_empty_iff_false, or_false]
        rw [cdfQuantile_le_iff μ hu]
        exact ⟨fun h ↦ ⟨hu, h⟩, fun h ↦ h.2⟩
    · have hq : cdfQuantile μ u = 0 := by simp only [cdfQuantile, hu, ite_false]
      by_cases hx : (0 : ℝ) ≤ x
      · simp only [mem_preimage, mem_Iic, hq, mem_union, mem_inter_iff]
        simp [hu, hx]
      · simp only [mem_preimage, mem_Iic, hq, mem_union, mem_inter_iff, hx, ite_false,
          mem_empty_iff_false, or_false]
        exact (iff_false_intro (fun h ↦ hu h.1)).symm
  rw [hset]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union
    (by split_ifs <;> simp)

/-- **Inverse transform sampling.** Let $\mu$ be a probability measure on $\mathbb{R}$ with quantile
function $Q_\mu$. The pushforward under $Q_\mu$ of Lebesgue measure restricted to $[0, 1]$ is
$\mu$. -/
theorem map_cdfQuantile_restrict_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measure.map (cdfQuantile μ) (volume.restrict (Icc (0 : ℝ) 1)) = μ := by
  have hIoo : volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Icc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc
  apply Eq.symm
  rw [← hIoo]
  apply Measure.ext_of_Iic _ _
  intro x
  rw [Measure.map_apply (measurable_cdfQuantile μ) measurableSet_Iic,
    Measure.restrict_apply ((measurable_cdfQuantile μ) measurableSet_Iic)]
  have hpre : cdfQuantile μ ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 =
      Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x) := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp only [mem_inter_iff, mem_preimage, mem_Iic, hu, and_true, true_and]
      exact cdfQuantile_le_iff μ hu
    · simp [hu]
  rw [hpre, Set.inter_comm]
  set c := cdf μ x with hc
  have hc0 : 0 ≤ c := cdf_nonneg μ x
  have hc1 : c ≤ 1 := cdf_le_one μ x
  rw [← ofReal_cdf μ x]
  by_cases hclt : c < 1
  · have hset : Iic c ∩ Ioo (0 : ℝ) 1 = Ioc 0 c := by
      ext u
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · intro h
        exact ⟨h.2.1, h.1⟩
      · intro h
        exact ⟨h.2, h.1, lt_of_le_of_lt h.2 hclt⟩
    rw [hset, Real.volume_Ioc]
    congr 1
    ring
  · have hceq : c = 1 := le_antisymm hc1 (le_of_not_gt hclt)
    have hset : Iic c ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
      rw [hceq]
      ext u
      simp only [mem_inter_iff, mem_Iic, mem_Ioo]
      constructor
      · intro h
        exact h.2
      · intro h
        exact ⟨h.2.le, h⟩
    rw [hset, Real.volume_Ioo, ← hc, hceq]
    norm_num

/-- The quantile inverts a strictly increasing cdf at every point: strict monotonicity keeps
every cdf value inside `(0, 1)`. -/
theorem cdfQuantile_cdf_of_strictMono (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : StrictMono (cdf μ)) (x : ℝ) :
    cdfQuantile μ (cdf μ x) = x := by
  have hx : cdf μ x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(cdf_nonneg μ (x - 1)).trans_lt (hs (sub_one_lt x)),
      (hs (lt_add_one x)).trans_le (cdf_le_one μ (x + 1))⟩
  apply le_antisymm
  · exact (cdfQuantile_le_iff μ hx).mpr le_rfl
  · by_contra h
    have hlt : cdfQuantile μ (cdf μ x) < x := lt_of_not_ge h
    exact (not_lt_of_ge (cdfQuantile_mem μ hx)) (hs hlt)

/-- **The cdf at the quantile on the range of the cdf.** Let $\mu$ be a measure on $\mathbb{R}$
with cumulative distribution function $F_\mu$ in Mathlib's sense (`ProbabilityTheory.cdf μ`,
equal to $x \mapsto \mu((-\infty, x])$ for a probability measure) and quantile function $Q_\mu$.
If $u \in (0, 1)$ is a value of $F_\mu$, then $F_\mu(Q_\mu(u)) = u$. -/
theorem cdf_cdfQuantile_eq_of_mem_range (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hrange : u ∈ range (cdf μ)) : cdf μ (cdfQuantile μ u) = u := by
  obtain ⟨y, rfl⟩ := hrange
  exact le_antisymm (monotone_cdf μ ((cdfQuantile_le_iff μ hu).2 le_rfl)) (cdfQuantile_mem μ hu)

/-- Below the quantile of a level the cdf is smaller than the level: for $u \in (0, 1)$, the set
$\{x : F_\mu(x) < u\}$ is the half-line $(-\infty, Q_\mu(u))$. -/
private theorem setOf_cdf_lt_eq_Iio (μ : Measure ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    {x | cdf μ x < u} = Iio (cdfQuantile μ u) := by
  ext x
  simp only [mem_ofPred_eq, mem_Iio, ← not_le, cdfQuantile_le_iff μ hu]

/-- For a continuous cdf and $u \in (0, 1)$, the event $\{F_\mu < u\}$ has probability $u$. -/
private theorem measure_cdf_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    μ {x | cdf μ x < u} = ENNReal.ofReal u := by
  set q := cdfQuantile μ u
  have hsing : μ {q} = 0 :=
    (MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
      μ q).1 hcont.continuousAt
  rw [setOf_cdf_lt_eq_Iio μ hu, ← Iic_sdiff_right, measure_sdiff_null hsing, ← ofReal_cdf,
    cdf_cdfQuantile_eq_of_continuous μ hcont hu]

/-- **Probability integral transform.** Let $\mu$ be a probability measure on $\mathbb{R}$ whose
cumulative distribution function $F_\mu(x) = \mu((-\infty, x])$ is continuous. Then the
pushforward of $\mu$ under $F_\mu$ is Lebesgue measure restricted to $[0, 1]$: if $X$ has law
$\mu$, then $F_\mu(X)$ is uniform on $[0, 1]$. Unlike
`QuantileLink.cdf_pushforward_eq_volume_restrict_Icc`, $F_\mu$ need not be strictly increasing. -/
theorem map_cdf_eq_volume_restrict_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) : μ.map (cdf μ) = volume.restrict (Icc (0 : ℝ) 1) := by
  have hm : Measurable (cdf μ) := (monotone_cdf μ).measurable
  refine Measure.ext_of_Iic _ _ fun c ↦ ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  change μ {x | cdf μ x ≤ c} = volume (Iic c ∩ Icc 0 1)
  -- For `c' ∈ (c, 1)` the event `{F ≤ c}` lies in `{F < c'}`, of probability `c'`.
  have hupper : ∀ c' ∈ Ioo c 1, 0 < c' → μ {x | cdf μ x ≤ c} ≤ ENNReal.ofReal c' :=
    fun c' hc' hc'0 ↦ (measure_mono (show {x | cdf μ x ≤ c} ⊆ {x | cdf μ x < c'} from
      fun _ hx ↦ lt_of_le_of_lt hx hc'.1)).trans_eq (measure_cdf_lt μ hcont ⟨hc'0, hc'.2⟩)
  rcases lt_or_ge c 0 with hc0 | hc0
  · have hF : {x | cdf μ x ≤ c} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ (cdf_nonneg μ x).not_gt (lt_of_le_of_lt hx hc0)
    have hI : Iic c ∩ Icc (0 : ℝ) 1 = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ (hx.2.1.trans hx.1).not_gt hc0
    rw [hF, hI, measure_empty, measure_empty]
  rcases lt_or_ge c 1 with hc1 | hc1
  · have hI : Iic c ∩ Icc (0 : ℝ) 1 = Icc 0 c :=
      ext fun x ↦ ⟨fun hx ↦ ⟨hx.2.1, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1, hx.2.trans hc1.le⟩⟩
    rw [hI, Real.volume_Icc, sub_zero]
    refine le_antisymm ?_ ?_
    · -- the upper bound `c'` tends to `c` from above
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set c' := min (c + ε) ((c + 1) / 2) with hc'
      have hc'c : c < c' := lt_min (by linarith [show (0 : ℝ) < ε from hε]) (by linarith)
      have hc'1 : c' < 1 := (min_le_right _ _).trans_lt (by linarith)
      calc μ {x | cdf μ x ≤ c} ≤ ENNReal.ofReal c' := hupper c' ⟨hc'c, hc'1⟩ (hc0.trans_lt hc'c)
        _ ≤ ENNReal.ofReal (c + ε) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
        _ = ENNReal.ofReal c + ε := by
          rw [ENNReal.ofReal_add hc0 ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    · rcases hc0.eq_or_lt with rfl | hc0'
      · simp
      · rw [← measure_cdf_lt μ hcont ⟨hc0', hc1⟩]
        refine measure_mono fun x hx ↦ ?_
        simp only [mem_ofPred_eq] at hx ⊢
        exact hx.le
  · have hF : {x | cdf μ x ≤ c} = univ := eq_univ_of_forall fun x ↦ (cdf_le_one μ x).trans hc1
    have hI : Iic c ∩ Icc (0 : ℝ) 1 = Icc 0 1 := inter_eq_right.2 fun x hx ↦ hx.2.trans hc1
    rw [hF, hI, measure_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- **A cdf whose range contains `(0, 1)` is continuous.** Let $\mu$ be a probability measure on
$\mathbb{R}$ with cumulative distribution function $F_\mu(x) = \mu((-\infty, x])$. If every
$u \in (0, 1)$ is a value of $F_\mu$, then $F_\mu$ is continuous: a jump would skip a level in
$(0, 1)$. -/
theorem continuous_cdf_of_Ioo_subset_range (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : Ioo (0 : ℝ) 1 ⊆ range (cdf μ)) : Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hmono := monotone_cdf μ
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have hle : Function.leftLim (cdf μ) x ≤ cdf μ x := hmono.leftLim_le le_rfl
  have h0 : 0 ≤ Function.leftLim (cdf μ) x :=
    (cdf_nonneg μ (x - 1)).trans (hmono.le_leftLim (sub_one_lt x))
  refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨y, hy⟩ := h (show (Function.leftLim (cdf μ) x + cdf μ x) / 2 ∈ Ioo (0 : ℝ) 1 from
    ⟨by linarith, by linarith [cdf_le_one μ x]⟩)
  rcases lt_or_ge y x with hyx | hyx
  · have := hmono.le_leftLim hyx
    linarith
  · have := hmono hyx
    linarith

/-- **The inverse of a bijective cdf is the quantile function.** Let $\mu$ be a measure on
$\mathbb{R}$ with cumulative distribution function $F_\mu$ in Mathlib's sense
(`ProbabilityTheory.cdf μ`, equal to $x \mapsto \mu((-\infty, x])$ for a probability measure) and
quantile function $Q_\mu$. Let $I \subseteq \mathbb{R}$ be open and let $G : \mathbb{R} \to
\mathbb{R}$ map $(0, 1)$ into $I$, with $G(F_\mu(x)) = x$ for $x \in I$ and $F_\mu(G(u)) = u$ for
$u \in (0, 1)$: $F_\mu$ restricted to $I$ is a bijection onto $(0, 1)$ with inverse $G$. Then
$Q_\mu = G$ on $(0, 1)$. -/
theorem eqOn_cdfQuantile_of_cdf_inverse (μ : Measure ℝ) {I : Set ℝ} (hI : IsOpen I)
    {G : ℝ → ℝ} (hG : MapsTo G (Ioo 0 1) I) (hGF : ∀ x ∈ I, G (cdf μ x) = x)
    (hFG : ∀ u ∈ Ioo (0 : ℝ) 1, cdf μ (G u) = u) : EqOn (cdfQuantile μ) G (Ioo 0 1) := by
  intro u hu
  refine le_antisymm ((cdfQuantile_le_iff μ hu).2 (hFG u hu).ge) (le_of_not_gt fun hlt ↦ ?_)
  -- a point of `I` just below `G u` would have the same cdf value `u`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI (G u) (hG hu)
  set z := max (cdfQuantile μ u) (G u - ε / 2)
  have hzG : z < G u := max_lt hlt (by linarith)
  have hz : z ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right (cdfQuantile μ u) (G u - ε / 2)])
  have hFz : cdf μ z = u := le_antisymm ((monotone_cdf μ hzG.le).trans (hFG u hu).le)
    ((cdfQuantile_mem μ hu).trans (monotone_cdf μ (le_max_left _ _)))
  have := hGF z hz
  rw [hFz] at this
  exact hzG.ne this.symm

/-- **Inversion method for a bijective cdf.** Let $\mu$ be a probability measure on $\mathbb{R}$
with cumulative distribution function $F_\mu(x) = \mu((-\infty, x])$. Let $I \subseteq \mathbb{R}$
be open and let $G : \mathbb{R} \to \mathbb{R}$ map $(0, 1)$ into $I$, with $G(F_\mu(x)) = x$ for
$x \in I$ and $F_\mu(G(u)) = u$ for $u \in (0, 1)$: $F_\mu$ restricted to $I$ is a bijection onto
$(0, 1)$ with inverse $G$. Then the pushforward of Lebesgue measure restricted to $[0, 1]$ under
$G$ is $\mu$: if $U$ is uniform on $[0, 1]$, then $G(U)$ has law $\mu$. -/
theorem map_volume_restrict_Icc_eq_of_cdf_inverse (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {I : Set ℝ} (hI : IsOpen I) {G : ℝ → ℝ} (hG : MapsTo G (Ioo 0 1) I)
    (hGF : ∀ x ∈ I, G (cdf μ x) = x) (hFG : ∀ u ∈ Ioo (0 : ℝ) 1, cdf μ (G u) = u) :
    (volume.restrict (Icc (0 : ℝ) 1)).map G = μ := by
  rw [← map_cdfQuantile_restrict_Icc μ]
  refine Measure.map_congr ?_
  have hIoo : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), u ∈ Ioo (0 : ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hIoo] with u hu
  exact (eqOn_cdfQuantile_of_cdf_inverse μ hI hG hGF hFG hu).symm

end ProbabilityTheory
