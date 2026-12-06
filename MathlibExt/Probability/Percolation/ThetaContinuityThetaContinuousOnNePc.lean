/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.PcNontrivial
public import MathlibExt.Probability.Percolation.ThetaContinuity

import MathlibExt.Probability.Percolation.SharpnessBelowPc
import MathlibExt.Probability.Percolation.BurtonKeane
import MathlibExt.Probability.Percolation.BurtonKeane.FiniteModification
import MathlibExt.Probability.Percolation.LabelledBondPercolation

/-!
# Continuity of the percolation probability away from the critical point

The percolation probability is continuous below the critical point because it vanishes there.
Above the critical point, a common-label coupling and uniqueness of the infinite cluster give
continuity from the left; finite-box approximations give upper semicontinuity.

## References

* H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes, IHÉS (version of
  7 October 2018), Proposition 3.2.
-/

@[expose] public section

namespace MathlibExt.Probability.Percolation.ThetaContinuityWanted

open MeasureTheory Filter Set StatMech StatMech.Percolation StatMech.Lattice
open MathlibExt.Probability.LabelledBondPercolation
open scoped NNReal Topology

open scoped Classical in
private noncomputable def labelConfig {E : Type*} (p : {p : ℝ≥0 // p ≤ 1})
    (labels : E → unitInterval) : ConfigSpace E :=
  fun e => decide (e ∈ retainedLabels labels ⟨p.1, p.1.coe_nonneg, by exact_mod_cast p.2⟩)

private theorem measurable_labelConfig {E : Type*} (p : {p : ℝ≥0 // p ≤ 1}) :
    Measurable (labelConfig (E := E) p) := by
  classical
  have hcfg : labelConfig (E := E) p =
      fun labels e => if (labels e : ℝ) ≤ p.1 then true else false := by
    funext labels e
    simp only [labelConfig, Bool.ite_true_left, Bool.or_false]
    congr 1
  rw [hcfg]
  exact measurable_pi_iff.mpr fun e =>
    Measurable.ite (measurableSet_le (measurable_subtype_coe.comp (measurable_pi_apply e))
      measurable_const) measurable_const measurable_const

private theorem map_labelConfig {E : Type*} (p : {p : ℝ≥0 // p ≤ 1}) :
    (uniformLabelLaw E).map (labelConfig p) = bernoulliProductMeasure p.1 p.2 := by
  classical
  have hm : Measurable (fun u : unitInterval => if (u : ℝ) ≤ p.1 then true else false) :=
    Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const)
      measurable_const measurable_const
  have hmap : (volume : Measure unitInterval).map
      (fun u : unitInterval => if (u : ℝ) ≤ p.1 then true else false) =
        bernoulliMeasure p.1 p.2 := by
    apply Measure.ext_of_singleton
    intro b
    cases b
    · rw [Measure.map_apply hm (measurableSet_singleton _), bernoulliMeasure_apply_false]
      have hpre : (fun u : unitInterval => if (u : ℝ) ≤ p.1 then true else false) ⁻¹' {false} =
          Ioi (⟨p.1, p.1.coe_nonneg, by exact_mod_cast p.2⟩ : unitInterval) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioi]
        simp
        rfl
      rw [hpre, unitInterval.volume_Ioi, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub p.2]
      rfl
    · rw [Measure.map_apply hm (measurableSet_singleton _), bernoulliMeasure_apply_true]
      have hpre : (fun u : unitInterval => if (u : ℝ) ≤ p.1 then true else false) ⁻¹' {true} =
          Iic (⟨p.1, p.1.coe_nonneg, by exact_mod_cast p.2⟩ : unitInterval) := by
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iic]
        simp
        rfl
      rw [hpre, unitInterval.volume_Iic, ENNReal.ofReal_coe_nnreal]
  have hcfg : labelConfig (E := E) p =
      fun labels e => if (labels e : ℝ) ≤ p.1 then true else false := by
    funext labels e
    simp only [labelConfig, Bool.ite_true_left, Bool.or_false]
    congr 1
  rw [hcfg]
  change (Measure.infinitePi (fun _ : E => (volume : Measure unitInterval))).map
    (fun labels e => if (labels e : ℝ) ≤ p.1 then true else false) = _
  rw [Measure.infinitePi_map_pi _ (fun _ => hm)]
  simp only [hmap, bernoulliProductMeasure]

private theorem theta_label (d : ℕ) (p : {p : ℝ≥0 // p ≤ 1}) :
    thetaOnUnit d p = (uniformLabelLaw (Sym2 (Site d))).real
      {labels | (cluster d (labelConfig p labels) (origin d)).Infinite} := by
  let _ : IsProbabilityMeasure (uniformLabelLaw (Sym2 (Site d))) := by
    unfold uniformLabelLaw
    infer_instance
  unfold thetaOnUnit theta percolationEvent
  rw [← map_labelConfig p, Measure.real, Measure.map_apply
    (measurable_labelConfig p) (measurableSet_clusterInfinite (origin d))]
  rfl

private theorem theta_mono (d : ℕ) : Monotone (thetaOnUnit d) := by
  classical
  let _ : IsProbabilityMeasure (uniformLabelLaw (Sym2 (Site d))) := by
    unfold uniformLabelLaw
    infer_instance
  intro p q hpq
  rw [theta_label, theta_label]
  exact measureReal_mono fun labels h => h.mono
    (cluster_mono (d := d) (by
        simp only [labelConfig, Pi.le_def, Bool.le_iff_imp, decide_eq_true_eq]
        exact retainedLabels_mono labels (by exact_mod_cast hpq)) (origin d))

private theorem theta_upper (d : ℕ) : UpperSemicontinuous (thetaOnUnit d) := by
  let f (n : ℕ) (p : {p : ℝ≥0 // p ≤ 1}) := crossProb d p.1 p.2 (n + 1)
  have hf_cont (n : ℕ) : Continuous (f n) := by
    have h := (continuousOn_crossProbReal (d := d) n (a := 0) (b := 1)
      (le_refl _) (le_refl _)).comp_continuous
      (NNReal.continuous_coe.comp continuous_subtype_val)
      (fun p : {p : ℝ≥0 // p ≤ 1} => ⟨p.1.coe_nonneg, by exact_mod_cast p.2⟩)
    convert h using 1
    funext p
    exact (crossProbReal_eq d (n + 1) p.1 p.2).symm
  have hf_bdd (p : {p : ℝ≥0 // p ≤ 1}) : BddBelow (range fun n => f n p) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact crossProb_nonneg d p.1 p.2 (n + 1)⟩
  have hinf : thetaOnUnit d = fun p => ⨅ n, f n p := by
    funext p
    exact ((isGLB_of_tendsto_atTop
      (fun _ _ h => crossProb_antitone d p.1 p.2 (Nat.succ_le_succ h))
      (tendsto_crossProb_theta p.1 p.2)).csInf_eq (range_nonempty _)).symm
  rw [hinf]
  exact upperSemicontinuous_ciInf hf_bdd (fun n => (hf_cont n).upperSemicontinuous)

private theorem connected_below (d : ℕ) (labels : Sym2 (Site d) → unitInterval)
    {p r : {p : ℝ≥0 // p ≤ 1}} (hr : r < p)
    (hne : ∀ e, (labels e : ℝ) ≠ p.1) {x y : Site d}
    (h : Connected d (labelConfig p labels) x y) :
    ∃ q : {p : ℝ≥0 // p ≤ 1}, r < q ∧ q < p ∧ Connected d (labelConfig q labels) x y := by
  classical
  obtain ⟨w⟩ := h
  induction w with
  | nil =>
    have hr' : r.1 < p.1 := hr
    obtain ⟨q, hrq, hqp⟩ := exists_between hr'
    exact ⟨⟨q, hqp.le.trans p.2⟩, hrq, hqp, connected_rfl⟩
  | @cons x z y hadj w ih =>
    obtain ⟨q, hrq, hqp, hzy⟩ := ih
    let a : ℝ≥0 := ⟨labels s(x, z), (labels s(x, z)).2.1⟩
    have hap : a < p.1 := by
      have hle : (labels s(x, z) : ℝ) ≤ p.1 := by
        simpa only [labelConfig, decide_eq_true_eq, retainedLabels, mem_ofPred_eq,
          ← Subtype.coe_le_coe] using hadj.2
      exact_mod_cast lt_of_le_of_ne hle (hne s(x, z))
    have hqp' : q.1 < p.1 := hqp
    obtain ⟨t, hmt, htp⟩ := exists_between (max_lt hqp' hap)
    let t' : {p : ℝ≥0 // p ≤ 1} := ⟨t, htp.le.trans p.2⟩
    have hqt : q ≤ t' := (le_max_left q.1 a).trans hmt.le
    have hat : (labels s(x, z) : ℝ) ≤ t := by
      exact_mod_cast (le_max_right q.1 a).trans hmt.le
    refine ⟨t', hrq.trans_le hqt, htp, ?_⟩
    exact (IsOpenEdge.connected ⟨hadj.1, by
      simpa only [labelConfig, decide_eq_true_eq, retainedLabels, mem_ofPred_eq,
        ← Subtype.coe_le_coe] using hat⟩).trans
      (connected_mono (by
        simp only [labelConfig, Pi.le_def, Bool.le_iff_imp, decide_eq_true_eq]
        exact retainedLabels_mono labels (by exact_mod_cast hqt)) hzy)

private theorem ae_infinite_exists (d : ℕ) (hd : 0 < d)
    (p : {p : ℝ≥0 // p ≤ 1}) (hp : pc d < p.1) :
    ∀ᵐ ω ∂(bernoulliProductMeasure (E := Sym2 (Site d)) p.1 p.2),
      ∃ x, (cluster d ω x).Infinite := by
  let μ := bernoulliProductMeasure (E := Sym2 (Site d)) p.1 p.2
  let S := {ω : ConfigSpace (Sym2 (Site d)) | numInfiniteClusters d ω ≠ 0}
  have hS : MeasurableSet S := measurable_numInfiniteClusters (d := d)
    (MeasurableSet.of_discrete (s := {k : ℕ∞ | k ≠ 0}))
  have hsub : percolationEvent d ⊆ S := by
    intro ω hω
    exact Set.encard_ne_zero.mpr ⟨cluster d ω (origin d), hω, origin d, rfl⟩
  have hne : μ S ≠ 0 := by
    intro hz
    have hz' : μ (percolationEvent d) = 0 := measure_mono_null hsub hz
    have hθ : theta d p.1 p.2 = 0 := by
      unfold theta
      change (μ (percolationEvent d)).toReal = 0
      rw [hz', ENNReal.toReal_zero]
    exact (not_le_of_gt hp) (le_pc_of_mem_subcriticalSet ⟨p.2, hθ⟩)
  have h1 : μ S = 1 := by
    have herg := BurtonKeaneWanted.bernoulli_lattice_ergodic hd p.1 p.2
    rcases herg.2 S hS (fun g => by
      ext ω
      simp [S, numInfiniteClusters_shift]) with hz | hfull
    · exact (hne hz).elim
    · exact hfull.trans (measure_univ : μ univ = 1)
  have hae : ∀ᵐ ω ∂μ, ω ∈ S := (mem_ae_iff_prob_eq_one hS).mpr h1
  filter_upwards [hae] with ω hω
  obtain ⟨C, hC, x, hCx⟩ := Set.encard_ne_zero.mp hω
  exact ⟨x, hCx ▸ hC⟩

private theorem theta_tendsto_from_below (d : ℕ) (hd : 0 < d)
    (p : {p : ℝ≥0 // p ≤ 1}) (hp : pc d < p.1) :
    ∃ q : ℕ → {p : ℝ≥0 // p ≤ 1}, (∀ n, q n < p) ∧
      Tendsto (fun n => thetaOnUnit d (q n)) atTop (𝓝 (thetaOnUnit d p)) := by
  classical
  obtain ⟨r, hcr, hrp⟩ := exists_between hp
  let r' : {p : ℝ≥0 // p ≤ 1} := ⟨r, hrp.le.trans p.2⟩
  obtain ⟨u, hu, humem, hut⟩ := exists_seq_strictMono_tendsto' hrp
  let q (n : ℕ) : {p : ℝ≥0 // p ≤ 1} := ⟨u n, (humem n).2.le.trans p.2⟩
  let μ := uniformLabelLaw (Sym2 (Site d))
  let _ : IsProbabilityMeasure μ := by unfold μ uniformLabelLaw; infer_instance
  let A (n : ℕ) := {labels | (cluster d (labelConfig (q n) labels) (origin d)).Infinite}
  have hmono : Monotone A := fun n m hnm labels h =>
    h.mono (cluster_mono (by
        simp only [labelConfig, Pi.le_def, Bool.le_iff_imp, decide_eq_true_eq]
        exact retainedLabels_mono labels (by exact_mod_cast (hu.monotone hnm))) (origin d))
  have hex : ∀ᵐ labels ∂μ, ∃ x, (cluster d (labelConfig r' labels) x).Infinite := by
    have h := ae_infinite_exists d hd r' hcr
    rw [← map_labelConfig r'] at h
    exact ae_of_ae_map (measurable_labelConfig r').aemeasurable h
  have huni : ∀ᵐ labels ∂μ, numInfiniteClusters d (labelConfig p labels) ≤ 1 := by
    have h := BurtonKeaneWanted.burton_keane_bernoulli d p.1 p.2
    rw [← map_labelConfig p] at h
    exact ae_of_ae_map (measurable_labelConfig p).aemeasurable h
  have hne : ∀ᵐ labels ∂μ, ∀ e, (labels e : ℝ) ≠ p.1 := by
    rw [ae_all_iff]
    intro e
    have h : ∀ᵐ u : unitInterval ∂volume,
        u ≠ ⟨p.1, p.1.coe_nonneg, by exact_mod_cast p.2⟩ := volume.ae_ne _
    have hm : μ.map (fun labels => labels e) = (volume : Measure unitInterval) :=
      Measure.infinitePi_map_eval _ e
    rw [← hm] at h
    simpa only [ne_eq, ← Subtype.val_inj] using
      ae_of_ae_map (measurable_pi_apply e).aemeasurable h
  have heq : (⋃ n, A n) =ᵐ[μ]
      {labels | (cluster d (labelConfig p labels) (origin d)).Infinite} := by
    filter_upwards [hex, huni, hne] with labels hex huni hne
    constructor
    · intro h
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      exact hn.mono (cluster_mono (by
        simp only [labelConfig, Pi.le_def, Bool.le_iff_imp, decide_eq_true_eq]
        exact retainedLabels_mono labels (by exact_mod_cast (humem n).2.le)) (origin d))
    · intro h
      obtain ⟨x, hx⟩ := hex
      have hxp : (cluster d (labelConfig p labels) x).Infinite :=
        hx.mono (cluster_mono (by
        simp only [labelConfig, Pi.le_def, Bool.le_iff_imp, decide_eq_true_eq]
        exact retainedLabels_mono labels (by exact_mod_cast hrp.le)) x)
      have hss := Set.encard_le_one_iff_subsingleton.mp huni
      have he : cluster d (labelConfig p labels) (origin d) =
          cluster d (labelConfig p labels) x :=
        hss ⟨h, origin d, rfl⟩ ⟨hxp, x, rfl⟩
      have hc : Connected d (labelConfig p labels) (origin d) x := by
        change x ∈ cluster d (labelConfig p labels) (origin d)
        rw [he]
        exact self_mem_cluster _ x
      obtain ⟨t, _, htp, hct⟩ := connected_below d labels (p := p) (r := r') hrp hne hc
      obtain ⟨n, hn⟩ := (hut.eventually (Ioi_mem_nhds (by change t.1 < p.1; exact htp))).exists
      have hcn : Connected d (labelConfig (q n) labels) (origin d) x :=
        connected_mono (by
        simp only [labelConfig, Pi.le_def, Bool.le_iff_imp, decide_eq_true_eq]
        exact retainedLabels_mono labels (by exact_mod_cast hn.le)) hct
      have hxn : (cluster d (labelConfig (q n) labels) x).Infinite :=
        hx.mono (cluster_mono (by
        simp only [labelConfig, Pi.le_def, Bool.le_iff_imp, decide_eq_true_eq]
        exact retainedLabels_mono labels (by exact_mod_cast (humem n).1.le)) x)
      exact mem_iUnion.mpr ⟨n, by
        change (cluster d (labelConfig (q n) labels) (origin d)).Infinite
        rwa [cluster_eq_of_connected hcn]⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [measure_congr heq] at ht
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp ht
  refine ⟨q, fun n => (humem n).2, ?_⟩
  simpa only [theta_label, Measure.real, Function.comp_def, q, A, μ] using hreal

private theorem theta_lower_above (d : ℕ) (hd : 0 < d)
    (p : {p : ℝ≥0 // p ≤ 1}) (hp : pc d < p.1) :
    LowerSemicontinuousAt (thetaOnUnit d) p := by
  intro y hy
  obtain ⟨q, hq, ht⟩ := theta_tendsto_from_below d hd p hp
  obtain ⟨n, hn⟩ := (ht.eventually (Ioi_mem_nhds hy)).exists
  have hnb : {s : {p : ℝ≥0 // p ≤ 1} | (q n).1 < s.1} ∈ 𝓝 p :=
    (continuous_subtype_val.tendsto p).eventually (Ioi_mem_nhds (hq n))
  filter_upwards [hnb] with s hs
  exact hn.trans_le (theta_mono d hs.le)

/-- **Continuity of θ away from p_c.** For Bernoulli bond percolation on `ℤ^d`, the map
`p ↦ θ_d(p)` is continuous on `[0, 1] \ {p_c(d)}`. Source: H. Duminil-Copin, *Introduction to
Bernoulli percolation*, lecture notes (2018), Proposition 3.2; the proof there uses the
uniqueness of the infinite cluster (Theorem 3.1) for continuity from the left above `p_c`. -/
public theorem theta_continuousOn_ne_pc (d : ℕ) :
    ContinuousOn (thetaOnUnit d) {p | p.1 ≠ pc d} := by
  rcases d with _ | d
  · have hzero : thetaOnUnit 0 = fun _ => (0 : ℝ) := by
      funext p
      have he : percolationEvent 0 = ∅ := by
        ext ω
        simp only [mem_percolationEvent, mem_empty_iff_false, iff_false]
        exact (Set.toFinite _).not_infinite
      simp [thetaOnUnit, theta, he]
    rw [hzero]
    exact continuous_const.continuousOn
  · intro p hp
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · have hnb : {q : {p : ℝ≥0 // p ≤ 1} | q.1 < pc (d + 1)} ∈ 𝓝 p :=
        (continuous_subtype_val.tendsto p).eventually (Iio_mem_nhds hlt)
      refine (continuous_const (y := (0 : ℝ))).continuousAt.congr ?_
      filter_upwards [hnb] with q hq
      exact (theta_eq_zero_of_lt_pc (Nat.succ_pos d) q.2 hq).symm
    · exact continuousAt_iff_lower_upperSemicontinuousAt.mpr
        ⟨theta_lower_above (d + 1) (Nat.succ_pos d) p hgt, theta_upper (d + 1) p⟩

end MathlibExt.Probability.Percolation.ThetaContinuityWanted
