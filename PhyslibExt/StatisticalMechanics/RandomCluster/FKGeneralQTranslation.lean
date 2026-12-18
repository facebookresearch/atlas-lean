/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.RandomCluster.UniquenessGeneralQ
public import PhyslibExt.StatisticalMechanics.RandomCluster.WiredTranslationInvariance
public import PhyslibExt.StatisticalMechanics.RandomCluster.FreeTranslationInvariance
public import PhyslibExt.StatisticalMechanics.RandomCluster.ErgodicOfUpperDecay
public import PhyslibExt.StatisticalMechanics.RandomCluster.InclusionExclusion

/-!
# Translation invariance of the free and wired infinite-volume FK measures

For `q ≥ 1` the free and wired infinite-volume random-cluster measures on `ℤ^d` are invariant under
lattice translations.

## i. Overview

The probability that a finite set of edges is all open is computed in the box `Λ_m` and in its
translate `v + Λ_m`; the two finite-volume quantities agree by relabeling vertices. For the wired
measure the translated boxes are squeezed between centred boxes of slightly smaller and larger
radius, and monotonicity in the domain (for increasing events, `q ≥ 1`) makes both sequences
converge to the infinite-volume value; the free measure is handled the same way with the
inequalities reversed. A probability measure on edge configurations is determined by the
probabilities of the events "all edges of `T` are open", so the shifted measure equals the original.
Both headlines are proved unconditionally (only `0 < p < 1` and `1 ≤ q`).

## ii. Key results

- `measure_eq_of_multiOpen_eq` : probability measures on `Bool`-configurations agreeing on all
  "every edge of `T` is open" events are equal.
- `wiredInfiniteVolume_isTranslationInvariant` : the wired infinite-volume measure is translation
  invariant.
- `freeInfiniteVolume_isTranslationInvariant` : the free infinite-volume measure is translation
  invariant.

## iii. Table of contents

- A. Wired measure: translated box masses
- B. Wired measure: squeezing and the limit
- C. Wired measure: translation invariance
- D. Free measure: translated box masses
- E. Free measure: squeezing and the limit
- F. Free measure: translation invariance

## iv. References

- G. Grimmett, *The Random-Cluster Model*, Springer (2006), Chapter 4.
-/

@[expose] public section

open MeasureTheory Filter Topology SimpleGraph Set
open StatMech.ConfigSpace StatMech.Lattice
open scoped BigOperators

namespace StatMech.FK

open StatMech.IsingFK

variable {d : ℕ}

/-! ## A. Wired measure: translated box masses -/

/-- The wired probability, in the translated box `v + Λ_m`, that all edges of the translate of `t ⊆
Λ_N` are open. -/
noncomputable def fkgqt_transBoxMass (v : Site d) (N : ℕ)
    (t : Finset (Sym2 (boxVerts d N))) (p q : ℝ) (m : ℕ) (hNm : N ≤ m) : ℝ :=
  med_multiMassProb
    (wiredFkProb (fvs_transBoxGraph d m v) (fvs_transBoxBoundary d m v) p q)
    (flc_transEdges v N t m hNm)

lemma fkgqt_centred_eq_translated_wired (m : ℕ) (v : Site d)
    (t : Finset (Sym2 (boxVerts d m))) (p q : ℝ) :
    med_multiMassProb (wiredFkProb (boxGraph d m) (boxBoundary d m) p q) t =
      med_multiMassProb
        (wiredFkProb (fvs_transBoxGraph d m v) (fvs_transBoxBoundary d m v) p q)
        (t.image (Sym2.map (fvs_transEquiv d m v))) := by
  unfold med_multiMassProb
  rw [← cdc_eventMassProb_reCfgIso_inv (fvs_transEquiv d m v)
    (wiredFkProb (boxGraph d m) (boxBoundary d m) p q)
    (wiredFkProb (fvs_transBoxGraph d m v) (fvs_transBoxBoundary d m v) p q)
    (fun omega ↦ fvs_wiredFkProb_reCfgIso (boxGraph d m) (fvs_transBoxGraph d m v)
      (boxBoundary d m) (fvs_transBoxBoundary d m v) (fvs_transEquiv d m v)
      (fvs_transEquiv_adj d m v) (fvs_transEquiv_boundary d m v) p q omega)
    (med_genericMultiOpenEvent t)]
  refine Finset.sum_congr rfl fun omega _ ↦ ?_
  rw [med_reCfgIso_preimage (fvs_transEquiv d m v) t]

lemma fkgqt_centred_med_eq_measure (n : ℕ)
    (tb : Finset (Sym2 (boxVerts d n))) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) :
    med_multiMassProb
        (wiredFkProb (boxGraph d n) (boxBoundary d n) p q) tb =
      (wiredFiniteMeasure d n hp hp1 hq :
        Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent (tb.image (edgeIncl d n))) := by
  rw [cdc_multiOpenEvent_image_eq_boxRestrict n tb]
  have hmeas : MeasurableSet
      (boxRestrict d n ⁻¹' cdc_boxMultiOpenEvent n tb) :=
    (continuous_boxRestrict d n).measurable MeasurableSet.of_discrete
  rw [fkgq_wiredFiniteMeasure_real_boxRestrictEvent n hp hp1 hq
    (cdc_boxMultiOpenEvent n tb) hmeas]
  rfl

lemma fkgqt_transBoxMass_eq_centred (v : Site d) (N : ℕ)
    (t : Finset (Sym2 (boxVerts d N))) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (m : ℕ) (hNm : N ≤ m) :
    fkgqt_transBoxMass v N t p q m hNm =
      (wiredFiniteMeasure d m hp hp1 hq :
        Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent (t.image (edgeIncl d N))) := by
  rw [fkgqt_transBoxMass]
  unfold flc_transEdges
  rw [← fkgqt_centred_eq_translated_wired m v
    (t.image (innerEdgeLE d hNm)) p q]
  rw [fkgqt_centred_med_eq_measure m (t.image (innerEdgeLE d hNm)) hp hp1 hq]
  congr 2
  rw [Finset.image_image]
  exact Finset.image_congr (fun eb _ ↦ edgeIncl_innerEdgeLE d hNm eb)

lemma fkgqt_transBoxMass_tendsto_centred_iv (v : Site d) (N : ℕ)
    (t : Finset (Sym2 (boxVerts d N))) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    Tendsto (fun k : ℕ ↦ fkgqt_transBoxMass v N t p q (N + k)
      (Nat.le_add_right N k)) atTop
      (𝓝 ((wiredInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent (t.image (edgeIncl d N))))) := by
  have hbase := fkgq_wired_infinite_measure N hp hp1 hq
    (cdc_boxMultiOpenEvent_isIncreasing (d := d) N t)
  rw [← cdc_multiOpenEvent_image_eq_boxRestrict N t] at hbase
  have hshift := hbase.comp (tendsto_add_atTop_nat N)
  refine hshift.congr' ?_
  filter_upwards with k
  simpa only [Function.comp_apply, Nat.add_comm] using
    (fkgqt_transBoxMass_eq_centred v N t hp hp1
      (zero_lt_one.trans_le hq) (N + k) (Nat.le_add_right N k)).symm

/-! ## B. Wired measure: squeezing and the limit -/

lemma fkgqt_squeeze_lower (v : Site d) (N : ℕ)
    (t : Finset (Sym2 (boxVerts d N))) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (m : ℕ) (hNm : N ≤ m) (hm : 1 ≤ m) :
    (wiredFiniteMeasure d (m + flc_vrad v + 1) hp hp1
        (zero_lt_one.trans_le hq) : Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent ((t.image (edgeIncl d N)).image
            (fun e ↦ (Multiplicative.ofAdd v) • e))) ≤
      fkgqt_transBoxMass v N t p q m hNm := by
  set c := flc_vrad v with hc
  have hsub : fvs_transBox d m v ⊆ box d (m + c + 1) :=
    (flc_transBox_subset_box v m).trans (box_mono d (by omega))
  have hdom := ocd_latticeWired_multiMass_dominated
    (Sin := fvs_transBox d m v) (Sout := box d (m + c + 1))
    (flc_incl hsub) (flc_incl_val hsub) (flc_incl_injective hsub)
    (boxBoundary d (m + c + 1)) (fvs_transBoxBoundary d m v)
    (flc_hmargin_transBox_in_box v hsub) (flc_hbdryIn_transBox hm v)
    hp hp1 hq (flc_transEdges v N t m hNm)
  rw [fkgqt_transBoxMass]
  refine le_trans ?_ hdom
  change (wiredFiniteMeasure d (m + c + 1) hp hp1
      (zero_lt_one.trans_le hq) : Measure (ConfigSpace (Sym2 (Site d)))).real
        (cdc_multiOpenEvent ((t.image (edgeIncl d N)).image
          (fun e ↦ (Multiplicative.ofAdd v) • e))) ≤
    med_multiMassProb
      (wiredFkProb (boxGraph d (m + c + 1)) (boxBoundary d (m + c + 1)) p q)
      ((flc_transEdges v N t m hNm).image (ocd_innerEdge (flc_incl hsub)))
  rw [fkgqt_centred_med_eq_measure (m + c + 1)
    ((flc_transEdges v N t m hNm).image
      (ocd_innerEdge (flc_incl hsub))) hp hp1 (zero_lt_one.trans_le hq)]
  apply le_of_eq
  congr 2
  rw [show edgeIncl d (m + c + 1) =
      Sym2.map (Subtype.val : boxVerts d (m + c + 1) → Site d) from rfl,
    flc_valImage_ocd_innerEdge_image hsub (flc_transEdges v N t m hNm),
    flc_valImage_transEdges v N t m hNm]

lemma fkgqt_squeeze_upper (v : Site d) (N : ℕ)
    (t : Finset (Sym2 (boxVerts d N))) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (m a : ℕ) (hNm : N ≤ m) (ha : 1 ≤ a)
    (hcond : a + flc_vrad v + 1 ≤ m)
    (tb : Finset (Sym2 (boxVerts d a)))
    (htb : tb.image (edgeIncl d a) =
      (t.image (edgeIncl d N)).image (fun e ↦ (Multiplicative.ofAdd v) • e)) :
    fkgqt_transBoxMass v N t p q m hNm ≤
      (wiredFiniteMeasure d a hp hp1 (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent ((t.image (edgeIncl d N)).image
            (fun e ↦ (Multiplicative.ofAdd v) • e))) := by
  have hsub : box d a ⊆ fvs_transBox d m v :=
    flc_box_subset_transBox v (by omega : a + flc_vrad v ≤ m)
  have hdom := ocd_latticeWired_multiMass_dominated
    (Sin := box d a) (Sout := fvs_transBox d m v)
    (flc_incl hsub) (flc_incl_val hsub) (flc_incl_injective hsub)
    (fvs_transBoxBoundary d m v) (boxBoundary d a)
    (flc_hmargin_box_in_transBox v hsub (by omega)) (flc_hbdryIn_box ha)
    hp hp1 hq tb
  have hkey : tb.image (ocd_innerEdge (flc_incl hsub)) =
      flc_transEdges v N t m hNm := by
    apply flc_image_eq_of_val_image_eq
    rw [flc_valImage_transEdges v N t m hNm,
      flc_valImage_ocd_innerEdge_image hsub tb,
      show Sym2.map (Subtype.val : boxVerts d a → Site d) = edgeIncl d a from rfl,
      htb]
  rw [fkgqt_transBoxMass, ← hkey]
  refine le_trans hdom ?_
  change med_multiMassProb (wiredFkProb (boxGraph d a) (boxBoundary d a) p q) tb ≤ _
  rw [fkgqt_centred_med_eq_measure a tb hp hp1 (zero_lt_one.trans_le hq), htb]

lemma fkgqt_transBoxMass_tendsto_translated_iv (v : Site d) (N : ℕ)
    (t : Finset (Sym2 (boxVerts d N))) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    Tendsto (fun k : ℕ ↦ fkgqt_transBoxMass v N t p q (N + k)
      (Nat.le_add_right N k)) atTop
      (𝓝 ((wiredInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent ((t.image (edgeIncl d N)).image
            (fun e ↦ (Multiplicative.ofAdd v) • e))))) := by
  classical
  let c := flc_vrad v
  let vs := (t.image (edgeIncl d N)).image
    (fun e ↦ (Multiplicative.ofAdd v) • e)
  obtain ⟨N', t', hvs⟩ := cdc_finset_in_box vs
  let L := (wiredInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) :
    Measure (ConfigSpace (Sym2 (Site d)))).real (cdc_multiOpenEvent vs)
  have hbase : Tendsto (fun r ↦
      (wiredFiniteMeasure d r hp hp1 (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 (Site d)))).real (cdc_multiOpenEvent vs))
      atTop (𝓝 L) := by
    have h := fkgq_wired_infinite_measure N' hp hp1 hq
      (cdc_boxMultiOpenEvent_isIncreasing (d := d) N' t')
    rw [← cdc_multiOpenEvent_image_eq_boxRestrict N' t', ← hvs] at h
    exact h
  have hlo : Tendsto (fun k : ℕ ↦
      (wiredFiniteMeasure d ((N + k) + c + 1) hp hp1
        (zero_lt_one.trans_le hq) : Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent vs)) atTop (𝓝 L) := by
    refine hbase.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun k hk ↦ by omega⟩
  have hhi : Tendsto (fun k : ℕ ↦
      (wiredFiniteMeasure d ((N + k) - c - 1) hp hp1
        (zero_lt_one.trans_le hq) : Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent vs)) atTop (𝓝 L) := by
    refine hbase.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b + N + c + 1, fun k hk ↦ by omega⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    change _ ≤ fkgqt_transBoxMass v N t p q (N + k) _
    simpa only [vs, c] using fkgqt_squeeze_lower v N t hp hp1 hq
      (N + k) (Nat.le_add_right N k) (by omega)
  · filter_upwards [eventually_ge_atTop (N' + c + 2)] with k hk
    have hNa : N' ≤ (N + k) - c - 1 := by omega
    have ha : 1 ≤ (N + k) - c - 1 := by omega
    have hcond : ((N + k) - c - 1) + flc_vrad v + 1 ≤ N + k := by
      change ((N + k) - c - 1) + c + 1 ≤ N + k
      omega
    have htb : (t'.image (innerEdgeLE d hNa)).image
        (edgeIncl d ((N + k) - c - 1)) = vs := by
      rw [Finset.image_image]
      calc
        t'.image (edgeIncl d ((N + k) - c - 1) ∘ innerEdgeLE d hNa) =
            t'.image (edgeIncl d N') := by
              apply Finset.image_congr
              intro eb _
              exact edgeIncl_innerEdgeLE d hNa eb
        _ = vs := hvs.symm
    change fkgqt_transBoxMass v N t p q (N + k) _ ≤ _
    simpa only [vs, c] using fkgqt_squeeze_upper v N t hp hp1 hq
      (N + k) ((N + k) - c - 1) (Nat.le_add_right N k) ha hcond
      (t'.image (innerEdgeLE d hNa)) htb

/-! ## C. Wired measure: translation invariance -/

/-- Let `μ` be a finite measure and fix a translation `v`. Suppose that for every box `Λ_N` and
every finite set `t` of edges with both endpoints in `Λ_N`, one real sequence converges both to
the real-valued `μ`-mass of the event "all edges of `t` are open" and to the real-valued `μ`-mass
of the event "all edges of the translate of `t` by `v` are open". Then every finite edge set `s`
and its translate by `v` have equal `μ`-masses of the event "all edges are open". -/
private lemma fkgqt_multiOpen_translation_of_tendsto
    {μ : Measure (ConfigSpace (Sym2 (Site d)))} [IsFiniteMeasure μ] (v : Site d)
    (s : Finset (Sym2 (Site d)))
    (hlim : ∀ (N : ℕ) (t : Finset (Sym2 (boxVerts d N))), ∃ f : ℕ → ℝ,
      Tendsto f atTop (𝓝 (μ.real (cdc_multiOpenEvent (t.image (edgeIncl d N))))) ∧
      Tendsto f atTop (𝓝 (μ.real (cdc_multiOpenEvent ((t.image (edgeIncl d N)).image
        (fun e ↦ (Multiplicative.ofAdd v) • e)))))) :
    μ (cdc_multiOpenEvent s) =
      μ (cdc_multiOpenEvent (s.image (fun e ↦ (Multiplicative.ofAdd v) • e))) := by
  obtain ⟨N, t, rfl⟩ := cdc_finset_in_box s
  obtain ⟨f, h1, h2⟩ := hlim N t
  exact (measureReal_eq_measureReal_iff).mp (tendsto_nhds_unique h1 h2)

lemma fkgqt_wired_multiOpen_translation (v : Site d)
    (s : Finset (Sym2 (Site d))) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    (wiredInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) : Measure _)
        (cdc_multiOpenEvent s) =
      (wiredInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) : Measure _)
        (cdc_multiOpenEvent (s.image
          (fun e ↦ (Multiplicative.ofAdd v) • e))) := by
  exact fkgqt_multiOpen_translation_of_tendsto v s fun N t ↦
    ⟨fun k : ℕ ↦ fkgqt_transBoxMass v N t p q (N + k) (Nat.le_add_right N k),
      fkgqt_transBoxMass_tendsto_centred_iv v N t hp hp1 hq,
      fkgqt_transBoxMass_tendsto_translated_iv v N t hp hp1 hq⟩

/-- Two probability measures on configurations of a countable edge set are equal if they agree on
every event "all edges of `T` are open". -/
lemma measure_eq_of_multiOpen_eq {E : Type*} [Countable E]
    (μ ν : Measure (ConfigSpace E))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hmom : ∀ T : Finset E, μ (fmu_multiOpen T) = ν (fmu_multiOpen T)) :
    μ = ν := by
  classical
  apply ext_of_generate_finite (measurableCylinders (fun _ : E => Bool))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro C hC
    obtain ⟨P, c, hexp⟩ := fmu_cylinder_expand C hC
    have hCmeas : MeasurableSet C :=
      MeasurableSet.of_mem_measurableCylinders hC
    have hμ := fmu_real_eq_sum (μ := μ) hCmeas P c hexp
    have hν := fmu_real_eq_sum (μ := ν) hCmeas P c hexp
    have hreal : μ.real C = ν.real C := by
      rw [hμ, hν]
      apply Finset.sum_congr rfl
      intro T hT
      congr 1
      unfold Measure.real
      rw [hmom T]
    unfold Measure.real at hreal
    exact (ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top μ C) (measure_ne_top ν C)).mp hreal
  · simp

/-- A probability measure on edge configurations of `ℤ^d` is translation invariant if, for every
`v` and every finite edge set `s`, the events "all edges of `s` are open" and "all edges of the
translate of `s` by `v` are open" have the same probability. -/
private lemma isTranslationInvariant_of_multiOpen_translation
    {μ : Measure (ConfigSpace (Sym2 (Site d)))} [IsProbabilityMeasure μ]
    (h : ∀ (v : Site d) (s : Finset (Sym2 (Site d))), μ (cdc_multiOpenEvent s) =
      μ (cdc_multiOpenEvent (s.image (fun e ↦ (Multiplicative.ofAdd v) • e)))) :
    ConfigSpace.IsTranslationInvariant (G := Multiplicative (Site d)) μ := by
  intro g
  have : IsProbabilityMeasure (Measure.map (shift g) μ) :=
    inferInstance
  refine ⟨measurable_shift g, ?_⟩
  apply measure_eq_of_multiOpen_eq
  intro T
  rw [Measure.map_apply (measurable_shift g) (fmu_multiOpen_measurable T),
    fmu_shift_multiOpen]
  have h' := (h (Multiplicative.toAdd g⁻¹) T).symm
  simp only [ofAdd_toAdd] at h'
  exact h'

/-- The wired infinite-volume random-cluster measure on `ℤ^d` is translation invariant for
`q ≥ 1`. -/
theorem wiredInfiniteVolume_isTranslationInvariant {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    ConfigSpace.IsTranslationInvariant (G := Multiplicative (Site d))
      (wiredInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 (Site d)))) := by
  exact isTranslationInvariant_of_multiOpen_translation fun v s ↦
    fkgqt_wired_multiOpen_translation v s hp hp1 hq

/-! ## D. Free measure: translated box masses -/

/-- The free probability, in the translated box `v + Λ_m`, that all edges of the translate of `t ⊆
Λ_N` are open. -/
noncomputable def fkgqt_transBoxMassFree (v : Site d) (N : ℕ)
    (t : Finset (Sym2 (boxVerts d N))) (p q : ℝ) (m : ℕ) (hNm : N ≤ m) : ℝ :=
  med_multiMassProb (fkProb (fvs_transBoxGraph d m v) p q)
    (flc_transEdges v N t m hNm)

lemma fkgqt_centred_eq_translated_free (m : ℕ) (v : Site d)
    (t : Finset (Sym2 (boxVerts d m))) (p q : ℝ) :
    med_multiMassProb (fkProb (boxGraph d m) p q) t =
      med_multiMassProb (fkProb (fvs_transBoxGraph d m v) p q)
        (t.image (Sym2.map (fvs_transEquiv d m v))) := by
  unfold med_multiMassProb
  rw [← cdc_eventMassProb_reCfgIso_inv (fvs_transEquiv d m v)
    (fkProb (boxGraph d m) p q)
    (fkProb (fvs_transBoxGraph d m v) p q)
    (fun omega ↦ fvs_fkProb_reCfgIso (boxGraph d m)
      (fvs_transBoxGraph d m v) (fvs_transEquiv d m v)
      (fvs_transEquiv_adj d m v) p q omega)
    (med_genericMultiOpenEvent t)]
  refine Finset.sum_congr rfl fun omega _ ↦ ?_
  rw [med_reCfgIso_preimage (fvs_transEquiv d m v) t]

lemma fkgqt_centred_med_eq_measure_free (n : ℕ)
    (tb : Finset (Sym2 (boxVerts d n))) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) :
    med_multiMassProb (fkProb (boxGraph d n) p q) tb =
      (freeFiniteMeasure d n hp hp1 hq :
        Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent (tb.image (edgeIncl d n))) := by
  rw [cdc_multiOpenEvent_image_eq_boxRestrict n tb]
  have hmeas : MeasurableSet
      (boxRestrict d n ⁻¹' cdc_boxMultiOpenEvent n tb) :=
    (continuous_boxRestrict d n).measurable MeasurableSet.of_discrete
  rw [freeFiniteMeasure_real_boxRestrictEvent n hp hp1 hq
    (cdc_boxMultiOpenEvent n tb) hmeas]
  rfl

lemma fkgqt_transBoxMassFree_eq_centred (v : Site d) (N : ℕ)
    (t : Finset (Sym2 (boxVerts d N))) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q)
    (m : ℕ) (hNm : N ≤ m) :
    fkgqt_transBoxMassFree v N t p q m hNm =
      (freeFiniteMeasure d m hp hp1 hq :
        Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent (t.image (edgeIncl d N))) := by
  rw [fkgqt_transBoxMassFree]
  unfold flc_transEdges
  rw [← fkgqt_centred_eq_translated_free m v
    (t.image (innerEdgeLE d hNm)) p q]
  rw [fkgqt_centred_med_eq_measure_free m
    (t.image (innerEdgeLE d hNm)) hp hp1 hq]
  congr 2
  rw [Finset.image_image]
  exact Finset.image_congr (fun eb _ ↦ edgeIncl_innerEdgeLE d hNm eb)

lemma fkgqt_transBoxMassFree_tendsto_centred_iv (v : Site d) (N : ℕ)
    (t : Finset (Sym2 (boxVerts d N))) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    Tendsto (fun k : ℕ ↦ fkgqt_transBoxMassFree v N t p q (N + k)
      (Nat.le_add_right N k)) atTop
      (𝓝 ((freeInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent (t.image (edgeIncl d N))))) := by
  have hbase := fkgq_free_infinite_measure N hp hp1 hq
    (cdc_boxMultiOpenEvent_isIncreasing (d := d) N t)
  rw [← cdc_multiOpenEvent_image_eq_boxRestrict N t] at hbase
  have hshift := hbase.comp (tendsto_add_atTop_nat N)
  refine hshift.congr' ?_
  filter_upwards with k
  simpa only [Function.comp_apply, Nat.add_comm] using
    (fkgqt_transBoxMassFree_eq_centred v N t hp hp1
      (zero_lt_one.trans_le hq) (N + k) (Nat.le_add_right N k)).symm

/-! ## E. Free measure: squeezing and the limit -/

lemma fkgqt_freeSqueeze_upper (v : Site d) (N : ℕ)
    (t : Finset (Sym2 (boxVerts d N))) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (m : ℕ) (hNm : N ≤ m) :
    fkgqt_transBoxMassFree v N t p q m hNm ≤
      (freeFiniteMeasure d (m + flc_vrad v + 1) hp hp1
        (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent ((t.image (edgeIncl d N)).image
            (fun e ↦ (Multiplicative.ofAdd v) • e))) := by
  set c := flc_vrad v with hc
  have hsub : fvs_transBox d m v ⊆ box d (m + c + 1) :=
    (flc_transBox_subset_box v m).trans (box_mono d (by omega))
  have hdom := bdp_latticeFree_multiMass_dominated
    (Sin := fvs_transBox d m v) (Sout := box d (m + c + 1))
    (flc_incl hsub) (flc_incl_val hsub) (flc_incl_injective hsub)
    hp hp1 hq (flc_transEdges v N t m hNm)
  rw [fkgqt_transBoxMassFree]
  refine hdom.trans (le_of_eq ?_)
  change med_multiMassProb (fkProb (boxGraph d (m + c + 1)) p q)
      ((flc_transEdges v N t m hNm).image
        (ocd_innerEdge (flc_incl hsub))) = _
  rw [fkgqt_centred_med_eq_measure_free (m + c + 1)
    ((flc_transEdges v N t m hNm).image
      (ocd_innerEdge (flc_incl hsub))) hp hp1
      (zero_lt_one.trans_le hq)]
  congr 2
  rw [show edgeIncl d (m + c + 1) =
      Sym2.map (Subtype.val : boxVerts d (m + c + 1) → Site d) from rfl,
    flc_valImage_ocd_innerEdge_image hsub (flc_transEdges v N t m hNm),
    flc_valImage_transEdges v N t m hNm]

lemma fkgqt_freeSqueeze_lower (v : Site d) (N : ℕ)
    (t : Finset (Sym2 (boxVerts d N))) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q)
    (m a : ℕ) (hNm : N ≤ m)
    (hcond : a + flc_vrad v + 1 ≤ m)
    (tb : Finset (Sym2 (boxVerts d a)))
    (htb : tb.image (edgeIncl d a) =
      (t.image (edgeIncl d N)).image
        (fun e ↦ (Multiplicative.ofAdd v) • e)) :
    (freeFiniteMeasure d a hp hp1 (zero_lt_one.trans_le hq) :
      Measure (ConfigSpace (Sym2 (Site d)))).real
        (cdc_multiOpenEvent ((t.image (edgeIncl d N)).image
          (fun e ↦ (Multiplicative.ofAdd v) • e))) ≤
      fkgqt_transBoxMassFree v N t p q m hNm := by
  have hsub : box d a ⊆ fvs_transBox d m v :=
    flc_box_subset_transBox v (by omega : a + flc_vrad v ≤ m)
  have hdom := bdp_latticeFree_multiMass_dominated
    (Sin := box d a) (Sout := fvs_transBox d m v)
    (flc_incl hsub) (flc_incl_val hsub) (flc_incl_injective hsub)
    hp hp1 hq tb
  have hkey : tb.image (ocd_innerEdge (flc_incl hsub)) =
      flc_transEdges v N t m hNm := by
    apply flc_image_eq_of_val_image_eq
    rw [flc_valImage_transEdges v N t m hNm,
      flc_valImage_ocd_innerEdge_image hsub tb,
      show Sym2.map (Subtype.val : boxVerts d a → Site d) =
        edgeIncl d a from rfl, htb]
  rw [fkgqt_transBoxMassFree, ← hkey]
  refine le_trans (le_of_eq ?_) hdom
  change _ = med_multiMassProb (fkProb (boxGraph d a) p q) tb
  rw [fkgqt_centred_med_eq_measure_free a tb hp hp1
    (zero_lt_one.trans_le hq), htb]

lemma fkgqt_transBoxMassFree_tendsto_translated_iv (v : Site d) (N : ℕ)
    (t : Finset (Sym2 (boxVerts d N))) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    Tendsto (fun k : ℕ ↦ fkgqt_transBoxMassFree v N t p q (N + k)
      (Nat.le_add_right N k)) atTop
      (𝓝 ((freeInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent ((t.image (edgeIncl d N)).image
            (fun e ↦ (Multiplicative.ofAdd v) • e))))) := by
  classical
  let c := flc_vrad v
  let vs := (t.image (edgeIncl d N)).image
    (fun e ↦ (Multiplicative.ofAdd v) • e)
  obtain ⟨N', t', hvs⟩ := cdc_finset_in_box vs
  let L := (freeInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) :
    Measure (ConfigSpace (Sym2 (Site d)))).real (cdc_multiOpenEvent vs)
  have hbase : Tendsto (fun r ↦
      (freeFiniteMeasure d r hp hp1 (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent vs)) atTop (𝓝 L) := by
    have h := fkgq_free_infinite_measure N' hp hp1 hq
      (cdc_boxMultiOpenEvent_isIncreasing (d := d) N' t')
    rw [← cdc_multiOpenEvent_image_eq_boxRestrict N' t', ← hvs] at h
    exact h
  have hlo : Tendsto (fun k : ℕ ↦
      (freeFiniteMeasure d ((N + k) - c - 1) hp hp1
        (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent vs)) atTop (𝓝 L) := by
    refine hbase.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b + N + c + 1, fun k hk ↦ by omega⟩
  have hhi : Tendsto (fun k : ℕ ↦
      (freeFiniteMeasure d ((N + k) + c + 1) hp hp1
        (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 (Site d)))).real
          (cdc_multiOpenEvent vs)) atTop (𝓝 L) := by
    refine hbase.comp ?_
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun k hk ↦ by omega⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (N' + c + 2)] with k hk
    have hNa : N' ≤ (N + k) - c - 1 := by omega
    have hcond : ((N + k) - c - 1) + flc_vrad v + 1 ≤ N + k := by
      change ((N + k) - c - 1) + c + 1 ≤ N + k
      omega
    have htb : (t'.image (innerEdgeLE d hNa)).image
        (edgeIncl d ((N + k) - c - 1)) = vs := by
      rw [Finset.image_image]
      calc
        t'.image (edgeIncl d ((N + k) - c - 1) ∘ innerEdgeLE d hNa) =
            t'.image (edgeIncl d N') := by
              apply Finset.image_congr
              intro eb _
              exact edgeIncl_innerEdgeLE d hNa eb
        _ = vs := hvs.symm
    change _ ≤ fkgqt_transBoxMassFree v N t p q (N + k) _
    simpa only [vs, c] using fkgqt_freeSqueeze_lower v N t hp hp1 hq
      (N + k) ((N + k) - c - 1) (Nat.le_add_right N k) hcond
      (t'.image (innerEdgeLE d hNa)) htb
  · filter_upwards with k
    change fkgqt_transBoxMassFree v N t p q (N + k) _ ≤ _
    simpa only [vs, c] using fkgqt_freeSqueeze_upper v N t hp hp1 hq
      (N + k) (Nat.le_add_right N k)

/-! ## F. Free measure: translation invariance -/

lemma fkgqt_free_multiOpen_translation (v : Site d)
    (s : Finset (Sym2 (Site d))) {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    (freeInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) : Measure _)
        (cdc_multiOpenEvent s) =
      (freeInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) : Measure _)
        (cdc_multiOpenEvent (s.image
          (fun e ↦ (Multiplicative.ofAdd v) • e))) := by
  exact fkgqt_multiOpen_translation_of_tendsto v s fun N t ↦
    ⟨fun k : ℕ ↦ fkgqt_transBoxMassFree v N t p q (N + k) (Nat.le_add_right N k),
      fkgqt_transBoxMassFree_tendsto_centred_iv v N t hp hp1 hq,
      fkgqt_transBoxMassFree_tendsto_translated_iv v N t hp hp1 hq⟩

/-- The free infinite-volume random-cluster measure on `ℤ^d` is translation invariant for
`q ≥ 1`. -/
theorem freeInfiniteVolume_isTranslationInvariant {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    ConfigSpace.IsTranslationInvariant (G := Multiplicative (Site d))
      (freeInfiniteVolume d hp hp1 (zero_lt_one.trans_le hq) :
        Measure (ConfigSpace (Sym2 (Site d)))) := by
  exact isTranslationInvariant_of_multiOpen_translation fun v s ↦
    fkgqt_free_multiOpen_translation v s hp hp1 hq

end StatMech.FK
