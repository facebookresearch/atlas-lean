/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Transcriptomics.GenerationStructuredBranchingSDE
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Vector.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Weighted empirical measures of a branching diffusion

Measurable genealogy data define a measure kernel for any nonnegative weights on the cell
addresses. The size of a binary generation and the bounded-test formula for a bind are
kept separate from any stochastic assumption on the genealogy.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace WantedExt.Biology.GenerationStructuredBranchingSDEWanted

/-- There are `2 ^ m` binary addresses at depth `m`, counted with multiplicity one.

Source: derived here. -/
theorem tsum_cells_length (m : ℕ) :
    ∑' a : Cell, (if a.length = m then (1 : ℝ≥0∞) else 0) = 2 ^ m := by
  classical
  let S : Set Cell := {a | a.length = m}
  let e : S ≃ (Fin m → Bool) := Equiv.vectorEquivFin Bool m
  have h : (fun a : Cell => if a.length = m then (1 : ℝ≥0∞) else 0) =
      S.indicator (fun _ => 1) := by
    funext a
    by_cases ha : a.length = m <;> simp [S, ha]
  rw [h, ← tsum_subtype]
  calc
    (∑' _ : S, (1 : ℝ≥0∞)) = ∑' _ : Fin m → Bool, (1 : ℝ≥0∞) :=
      e.tsum_eq (fun _ => (1 : ℝ≥0∞))
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]

section Measures

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {G : Genealogy g Ω}

/-- The measurability requirements on the genealogy fields in `IsBranchingSDE`.

Source: derived here. -/
abbrev GenealogyMeasurable (G : Genealogy g Ω) : Prop :=
  ∀ a, Measurable (G.birth a) ∧ Measurable (G.lifetime a) ∧ Measurable (G.divides a) ∧
    Measurable (fun p : ℝ≥0 × Ω => G.path a p.2 p.1)

lemma measurableSet_alive_prod (a : Cell) (hb : Measurable (G.birth a))
    (hl : Measurable (G.lifetime a)) :
    MeasurableSet {p : ℝ≥0 × Ω | Alive G p.1 p.2 a} := by
  have ht : Measurable (fun p : ℝ≥0 × Ω => (p.1 : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp measurable_fst
  have hb' := hb.comp (measurable_snd : Measurable (Prod.snd : ℝ≥0 × Ω → Ω))
  have hl' := hl.comp (measurable_snd : Measurable (Prod.snd : ℝ≥0 × Ω → Ω))
  exact (measurableSet_le hb' ht).inter (measurableSet_lt ht (hb'.add hl'))

lemma measurableSet_alive (t : ℝ≥0) (a : Cell) (hb : Measurable (G.birth a))
    (hl : Measurable (G.lifetime a)) : MeasurableSet {ω | Alive G t ω a} :=
  (measurableSet_alive_prod a hb hl).preimage (measurable_const.prodMk measurable_id)

lemma measurable_position_prod (a : Cell) (hb : Measurable (G.birth a))
    (hp : Measurable (fun p : ℝ≥0 × Ω => G.path a p.2 p.1)) :
    Measurable (fun p : ℝ≥0 × Ω => position G p.1 p.2 a) := by
  unfold position
  have ht : Measurable (fun p : ℝ≥0 × Ω => (p.1 : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  exact hp.comp ((measurable_real_toNNReal.comp
    (ht.sub (hb.ennreal_toReal.comp measurable_snd))).prodMk measurable_snd)

lemma measurable_position (t : ℝ≥0) (a : Cell) (hb : Measurable (G.birth a))
    (hp : Measurable (fun p : ℝ≥0 × Ω => G.path a p.2 p.1)) :
    Measurable (fun ω => position G t ω a) :=
  (measurable_position_prod a hb hp).comp (measurable_const.prodMk measurable_id)

omit [MeasurableSpace Ω] in
/-- Give each living address `a` weight `w a` at its current position.

Source: derived here. -/
noncomputable def weightedEmpirical (w : Cell → ℝ≥0∞) (G : Genealogy g Ω)
    (t : ℝ≥0) (ω : Ω) : Measure (State g) := by
  classical
  exact Measure.sum (fun a =>
    if Alive G t ω a then w a • Measure.dirac (position G t ω a) else 0)

/-- The weighted empirical measure is a measurable function of time and sample.

Source: derived here. -/
theorem measurable_weightedEmpirical_prod (w : Cell → ℝ≥0∞) (hm : GenealogyMeasurable G) :
    Measurable (fun p : ℝ≥0 × Ω => weightedEmpirical w G p.1 p.2) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [weightedEmpirical, Measure.sum_apply _ hs,
    apply_ite (fun μ : Measure (State g) => μ s), smul_apply, smul_eq_mul, zero_apply]
  refine Measurable.tsum fun a => ?_
  have hp := measurable_position_prod a (hm a).1 (hm a).2.2.2
  have ha := measurableSet_alive_prod a (hm a).1 (hm a).2.1
  exact (measurable_const.mul ((Measure.measurable_coe hs).comp
    (Measure.measurable_dirac.comp hp))).ite ha measurable_const

/-- The kernel at a fixed observation time.

Source: derived here. -/
theorem measurable_weightedEmpirical (w : Cell → ℝ≥0∞) (t : ℝ≥0) (hm : GenealogyMeasurable G) :
    Measurable (weightedEmpirical w G t) :=
  (measurable_weightedEmpirical_prod w hm).comp (measurable_const.prodMk measurable_id)

omit [MeasurableSpace Ω] in
/-- The generation kernel uses weight one exactly at its own depth.

Source: derived here. -/
theorem generationMeasure_eq_weighted (t : ℝ≥0) (ω : Ω) (m : ℕ) :
    generationMeasure G t ω m =
      weightedEmpirical (fun a => if a.length = m then 1 else 0) G t ω := by
  classical
  rw [generationMeasure, weightedEmpirical]
  congr 1
  funext a
  by_cases ha : Alive G t ω a <;> by_cases hm : a.length = m <;> simp [ha, hm]

lemma measurable_generationMeasure_prod (m : ℕ) (hm : GenealogyMeasurable G) :
    Measurable (fun p : ℝ≥0 × Ω => generationMeasure G p.1 p.2 m) := by
  simp_rw [generationMeasure_eq_weighted]
  exact measurable_weightedEmpirical_prod (fun a => if a.length = m then 1 else 0) hm

lemma measurable_generationMeasure (t : ℝ≥0) (m : ℕ) (hm : GenealogyMeasurable G) :
    Measurable (fun ω => generationMeasure G t ω m) :=
  (measurable_generationMeasure_prod m hm).comp (measurable_const.prodMk measurable_id)

end Measures

section Pairing

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

private lemma toReal_lintegral_bind_of_bound (P : Measure Ω) (κ : Ω → Measure X)
    (hκ : Measurable κ) (hmass : ∫⁻ ω, κ ω univ ∂P ≠ ∞) {f : X → ℝ≥0∞}
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, f x ≤ ENNReal.ofReal C) :
    Integrable (fun ω => (∫⁻ x, f x ∂κ ω).toReal) P ∧
      (∫⁻ x, f x ∂P.bind κ).toReal = ∫ ω, (∫⁻ x, f x ∂κ ω).toReal ∂P := by
  let v (ω : Ω) := ∫⁻ x, f x ∂κ ω
  have hv : Measurable v := (Measure.measurable_lintegral hf).comp hκ
  have hu : Measurable (fun ω => κ ω univ) := (Measure.measurable_coe MeasurableSet.univ).comp hκ
  have hb (ω : Ω) : v ω ≤ ENNReal.ofReal C * κ ω univ :=
    (lintegral_mono hC).trans_eq (lintegral_const _)
  have hInt : ∫⁻ ω, v ω ∂P ≠ ∞ := by
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmass)
    exact (lintegral_mono hb).trans_eq (lintegral_const_mul _ hu)
  refine ⟨integrable_toReal_of_lintegral_ne_top hv.aemeasurable hInt, ?_⟩
  change (∫⁻ x, f x ∂P.bind κ).toReal = ∫ ω, (v ω).toReal ∂P
  rw [integral_toReal hv.aemeasurable (ae_lt_top hv hInt),
    Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable]

/-- Let `κ` be a measurable kernel of measures and assume its total mass has finite integral
against `P`. For any bounded measurable real test `θ`, the map `ω ↦ ∫ θ d(κ ω)` is integrable
against `P`, and its integral equals the integral of `θ` against `P.bind κ`.

Source: derived here. -/
theorem integral_bind_of_bounded (P : Measure Ω) (κ : Ω → Measure X) (hκ : Measurable κ)
    (hmass : ∫⁻ ω, κ ω univ ∂P ≠ ∞) (θ : X → ℝ) (hθ : Measurable θ) (C : ℝ)
    (hC : ∀ x, |θ x| ≤ C) :
    Integrable (fun ω => ∫ x, θ x ∂κ ω) P ∧
      (∫ x, θ x ∂P.bind κ) = ∫ ω, (∫ x, θ x ∂κ ω) ∂P := by
  let f (x : X) := ENNReal.ofReal (θ x)
  let z (x : X) := ENNReal.ofReal (-θ x)
  obtain ⟨hf, ef⟩ := toReal_lintegral_bind_of_bound P κ hκ hmass (f := f) hθ.ennreal_ofReal
    (fun x => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x)))
  obtain ⟨hz, ez⟩ := toReal_lintegral_bind_of_bound P κ hκ hmass (f := z) hθ.neg.ennreal_ofReal
    (fun x => ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (hC x)))
  have hc : ∀ᵐ ω ∂P, κ ω univ < ∞ :=
    ae_lt_top ((Measure.measurable_coe MeasurableSet.univ).comp hκ) hmass
  have hDec : (fun ω => ∫ x, θ x ∂κ ω) =ᵐ[P]
      fun ω => (∫⁻ x, f x ∂κ ω).toReal - (∫⁻ x, z x ∂κ ω).toReal := by
    filter_upwards [hc] with ω hω
    let _ : IsFiniteMeasure (κ ω) := ⟨hω⟩
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (Integrable.of_bound hθ.aestronglyMeasurable C (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs] using hC x))
  refine ⟨(hf.sub hz).congr hDec.symm, ?_⟩
  let _ : IsFiniteMeasure (P.bind κ) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]
    exact lt_top_iff_ne_top.mpr hmass⟩
  have hi : Integrable θ (P.bind κ) := Integrable.of_bound hθ.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC x)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  change (∫⁻ x, f x ∂P.bind κ).toReal - (∫⁻ x, z x ∂P.bind κ).toReal = _
  rw [ef, ez, integral_congr_ae hDec]
  exact (integral_sub hf hz).symm

end Pairing

end WantedExt.Biology.GenerationStructuredBranchingSDEWanted
