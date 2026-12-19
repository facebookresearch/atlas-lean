/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.CyclicalPedigree
public import MathlibExt.Probability.Distributions.FiniteMultinomialHistogram

import Mathlib.Logic.Equiv.Sum
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Directed configuration law of the cyclical pedigree

Blath, Kadow and Ortgiese (2014), preprint arXiv:1405.7276, Proposition 2.1. The incoming
half-edges are represented by an independent uniform allocation of the `2n` half-edge labels
to vertices. The allocation's histogram is the multinomial in-degree sequence. An independent
uniform bijection from the outgoing slots to the incoming labels is the configuration matching.
The resulting law equals the original pedigree law even before forgetting outgoing slot labels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Domains.Biology.PopulationGenetics.CyclicalPedigree

/-- Uniformly match the outgoing slots to the labelled incoming half-edges of a fixed
allocation `a`. The target of a matched edge is the vertex carrying its incoming half-edge. -/
noncomputable def matchingLaw {n : ℕ} (a : Pedigree n) : Measure (Pedigree n) :=
  ((PMF.uniformFintype (Equiv.Perm (Fin n × Fin 2))).map
    (fun σ : Equiv.Perm (Fin n × Fin 2) => a ∘ σ)).toMeasure

instance {n : ℕ} (a : Pedigree n) : IsProbabilityMeasure (matchingLaw a) := by
  unfold matchingLaw
  infer_instance

/-- Reindexing the incoming labels leaves the matching law unchanged. -/
theorem matchingLaw_reindex {n : ℕ} (a : Pedigree n) (τ : Equiv.Perm (Fin n × Fin 2)) :
    matchingLaw (a ∘ τ) = matchingLaw a := by
  have hp : (PMF.uniformFintype (Equiv.Perm (Fin n × Fin 2))).map
        (fun σ : Equiv.Perm (Fin n × Fin 2) => (a ∘ τ) ∘ σ) =
      (PMF.uniformFintype (Equiv.Perm (Fin n × Fin 2))).map
        (fun σ : Equiv.Perm (Fin n × Fin 2) => a ∘ σ) := by
    classical
    ext b
    simp only [PMF.map_apply, PMF.uniformFintype_apply]
    let e : Equiv.Perm (Fin n × Fin 2) ≃ Equiv.Perm (Fin n × Fin 2) :=
      ⟨fun σ => σ.trans τ, fun σ => σ.trans τ.symm,
        fun σ => Equiv.ext fun i => τ.symm_apply_apply (σ i),
        fun σ => Equiv.ext fun i => τ.apply_symm_apply (σ i)⟩
    convert e.tsum_eq (fun σ => if b = a ∘ σ then
      (Fintype.card (Equiv.Perm (Fin n × Fin 2)) : ℝ≥0∞)⁻¹ else 0) using 1 <;>
      apply tsum_congr <;> intro σ <;> split <;> simp_all [e, Function.comp_assoc]
  exact congrArg PMF.toMeasure hp

private theorem inDegree_reindex {n : ℕ} (a : Pedigree n) (σ : Equiv.Perm (Fin n × Fin 2)) :
    Pedigree.inDegree (a ∘ σ) = a.inDegree := by
  funext w
  simp only [Pedigree.inDegree, Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => if a i = w then 1 else 0)

private theorem exists_reindex_of_inDegree_eq {n : ℕ} {a b : Pedigree n}
    (h : a.inDegree = b.inDegree) : ∃ σ : Equiv.Perm (Fin n × Fin 2), a ∘ σ = b := by
  let e (w : Fin n) : {i // b i = w} ≃ {i // a i = w} := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_subtype, Pedigree.inDegree] using (congrFun h w).symm)
  let σ := (Equiv.sigmaFiberEquiv b).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv a))
  refine ⟨σ, ?_⟩
  funext i
  exact (e (b i) ⟨i, rfl⟩).property

/-- The law of the uniformly matched graph depends only on the given incoming degree vector,
not on how the incoming half-edges were labelled. -/
theorem matchingLaw_eq_of_inDegree_eq {n : ℕ} {a b : Pedigree n}
    (h : a.inDegree = b.inDegree) : matchingLaw a = matchingLaw b := by
  obtain ⟨σ, rfl⟩ := exists_reindex_of_inDegree_eq h
  exact (matchingLaw_reindex a σ).symm

variable (n : ℕ) [NeZero n]

private theorem law_singleton_ne_zero (b : Pedigree n) : law n {b} ≠ 0 := by
  simp [law, Measure.pi_singleton]

/-- At any attainable incoming degree vector, conditioning the pedigree on its in-degree
sequence gives the uniform matching law on the labelled outgoing slots. -/
theorem matchingLaw_eq_cond (a : Pedigree n) :
    matchingLaw a = ProbabilityTheory.cond (law n) {b | b.inDegree = a.inDegree} := by
  classical
  let S : Set (Pedigree n) := {b | b.inDegree = a.inDegree}
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have hSne : law n S ≠ 0 := by
    have hle : law n {a} ≤ law n S := measure_mono (Set.singleton_subset_iff.mpr rfl)
    exact fun h => law_singleton_ne_zero n a (le_antisymm (h ▸ hle) bot_le)
  let ν := ProbabilityTheory.cond (law n) S
  let : IsProbabilityMeasure ν := by
    constructor
    rw [cond_apply hS, Set.inter_univ, ENNReal.inv_mul_cancel hSne (measure_ne_top _ _)]
  have hzero (b : Pedigree n) (hb : b ∉ S) : matchingLaw a {b} = 0 := by
    simp only [matchingLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.map_apply]
    have h (σ : Equiv.Perm (Fin n × Fin 2)) : b ≠ a ∘ σ :=
      fun he => hb (he.symm ▸ inDegree_reindex a σ)
    simp [h]
  have hmap (τ : Equiv.Perm (Fin n × Fin 2)) :
      (matchingLaw a).map (fun b => b ∘ τ) = matchingLaw a := by
    rw [matchingLaw, PMF.toMeasure_map (fun x : Pedigree n => x ∘ τ) _ (measurable_of_countable _),
      PMF.map_comp]
    have hp : (PMF.uniformFintype (Equiv.Perm (Fin n × Fin 2))).map
          (fun σ : Equiv.Perm (Fin n × Fin 2) => (a ∘ σ) ∘ τ) =
        (PMF.uniformFintype (Equiv.Perm (Fin n × Fin 2))).map
          (fun σ : Equiv.Perm (Fin n × Fin 2) => a ∘ σ) := by
      ext b
      simp only [PMF.map_apply, PMF.uniformFintype_apply]
      let e : Equiv.Perm (Fin n × Fin 2) ≃ Equiv.Perm (Fin n × Fin 2) :=
        ⟨fun σ => τ.trans σ, fun σ => τ.symm.trans σ,
          fun σ => Equiv.ext fun i => congrArg σ (τ.apply_symm_apply i),
          fun σ => Equiv.ext fun i => congrArg σ (τ.symm_apply_apply i)⟩
      convert e.tsum_eq (fun σ => if b = a ∘ σ then
        (Fintype.card (Equiv.Perm (Fin n × Fin 2)) : ℝ≥0∞)⁻¹ else 0) using 1 <;>
        apply tsum_congr <;> intro σ <;> split <;> simp_all [e, Function.comp_assoc]
    exact congrArg PMF.toMeasure hp
  have huniform (b : Pedigree n) (hb : b ∈ S) : matchingLaw a {b} = matchingLaw a {a} := by
    obtain ⟨τ, rfl⟩ := exists_reindex_of_inDegree_eq (show b.inDegree = a.inDegree from hb).symm
    have hp : (fun x : Pedigree n => x ∘ τ) ⁻¹' ({a ∘ τ} : Set (Pedigree n)) = {a} := by
      ext x
      change (x ∘ τ = a ∘ τ) ↔ x = a
      exact ⟨fun hx => funext fun i => by simpa using congrFun hx (τ.symm i),
        fun hx => congrArg (fun y : Pedigree n => y ∘ τ) hx⟩
    calc
      matchingLaw a {a ∘ τ} = (matchingLaw a).map (fun x => x ∘ τ) {a ∘ τ} := by rw [hmap τ]
      _ = matchingLaw a {a} := by
        rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hp]
  have hlaw (b c : Pedigree n) : law n {b} = law n {c} := by
    simp [law, Measure.pi_singleton]
  have hν (b : Pedigree n) : ν {b} = if b ∈ S then ν {a} else 0 := by
    rw [show ν = ProbabilityTheory.cond (law n) S from rfl, cond_apply hS, cond_apply hS]
    by_cases hb : b ∈ S
    · simp [hb, hlaw b a, show a ∈ S from rfl]
    · simp [hb, Set.inter_singleton_of_notMem]
  have hμ (b : Pedigree n) : matchingLaw a {b} = if b ∈ S then matchingLaw a {a} else 0 := by
    split_ifs with hb
    · exact huniform b hb
    · exact hzero b hb
  have hmass (μ : Measure (Pedigree n)) [IsProbabilityMeasure μ]
      (h : ∀ b : Pedigree n, μ {b} = if b ∈ S then μ {a} else 0) :
      (Finset.univ.filter (· ∈ S)).card • μ {a} = 1 := by
    calc
      _ = ∑ b ∈ Finset.univ.filter (· ∈ S), μ {a} := (Finset.sum_const _).symm
      _ = ∑ b : Pedigree n, μ {b} := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl (fun b _ => (h b).symm)
      _ = 1 := by simp
  have hc : (0 : ℝ≥0∞) < ((Finset.univ.filter (· ∈ S)).card : ℕ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨a, by simp [S]⟩
  have he : matchingLaw a {a} = ν {a} := by
    have hm := (hmass (matchingLaw a) hμ).trans (hmass ν hν).symm
    rw [nsmul_eq_mul, nsmul_eq_mul] at hm
    exact (ENNReal.mul_left_inj hc.ne' (ENNReal.natCast_ne_top _)).mp (by simpa [mul_comm] using hm)
  apply Measure.ext_of_singleton
  intro b
  rw [hμ, hν, he]

/-- The configuration sampling law, with each allocation of incoming half-edges indexed by
`Fin n × Fin 2` and a uniform permutation matching outgoing slots to those labels. -/
noncomputable def configurationLaw : Measure (Pedigree n) :=
  ∑ σ : Equiv.Perm (Fin n × Fin 2),
    PMF.uniformFintype (Equiv.Perm (Fin n × Fin 2)) σ • (law n).map (fun a => a ∘ σ)

/-- A fixed permutation of the labelled slots preserves the product of uniform target laws. -/
theorem law_map_perm (σ : Equiv.Perm (Fin n × Fin 2)) :
    (law n).map (fun a => a ∘ σ) = law n := by
  have heq : (fun a : Pedigree n => a ∘ σ) =
      MeasurableEquiv.piCongrLeft (fun _ => Fin n) σ.symm := by
    funext a i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Fin n) σ.symm a (σ i)).symm
  rw [heq]
  exact Measure.pi_map_piCongrLeft σ.symm (fun _ => (PMF.uniformFintype (Fin n)).toMeasure)

/-- The uniformly matched configuration and the cyclical pedigree have the same law. -/
theorem configurationLaw_eq : configurationLaw n = law n := by
  rw [configurationLaw]
  simp only [law_map_perm, ← Finset.sum_smul]
  have h := PMF.tsum_coe (PMF.uniformFintype (Equiv.Perm (Fin n × Fin 2)))
  rw [tsum_fintype] at h
  rw [h, one_smul]

/-- The multinomial distribution of the labelled allocation's in-degree sequence. -/
noncomputable def inDegreePMF : PMF (Fin n → ℕ) :=
  multinomial (2 * n) (fun _ : Fin n => (n : ℝ)⁻¹) (fun _ => by positivity)
    (by simp [nsmul_eq_mul])

/-- The in-degree sequence has the multinomial law for `2n` trials in `n` equally likely
categories. -/
theorem inDegree_hasLaw_multinomial :
    HasLaw (Pedigree.inDegree (n := n)) (inDegreePMF n).toMeasure (law n) := by
  unfold inDegreePMF
  let ν := (PMF.uniformFintype (Fin n)).toMeasure
  let e : Fin (2 * n) ≃ Fin n × Fin 2 := (finCongr (Nat.mul_comm 2 n)).trans finProdFinEquiv.symm
  have hν (w : Fin n) : ν.real {w} = (n : ℝ)⁻¹ := by
    simp [ν, Measure.real, ENNReal.toReal_inv]
  have hx (i : Fin (2 * n)) : HasLaw (fun p : Pedigree n => p (e i)) ν (law n) :=
    (measurePreserving_eval (fun _ : Fin n × Fin 2 => ν) (e i)).hasLaw
  have hind : iIndepFun (fun i (p : Pedigree n) => p (e i)) (law n) := by
    exact (iIndepFun_pi (μ := fun _ : Fin n × Fin 2 => ν) (X := fun _ => id)
      (fun _ => measurable_id.aemeasurable)).precomp e.injective
  convert hind.hasLaw_fin_histogram hx using 1
  · funext p w
    simp only [Pedigree.inDegree, Finset.card_filter]
    exact (e.sum_comp (fun i => if p i = w then 1 else 0)).symm
  · simp only [hν]

/-- The fixed-degree law at `d`. On attainable degree vectors this is uniform matching of any
allocation of the incoming labels with degree vector `d`; it is zero on unattainable vectors. -/
noncomputable def fixedDegreeLaw (d : Fin n → ℕ) : Measure (Pedigree n) :=
  ProbabilityTheory.cond (law n) {a | a.inDegree = d}

/-- Any allocation realizing a degree vector gives the same fixed-degree law. -/
theorem matchingLaw_eq_fixedDegreeLaw (a : Pedigree n) :
    matchingLaw a = fixedDegreeLaw n a.inDegree := matchingLaw_eq_cond n a

/-- The configuration law is the mixture of uniform matching laws under the multinomial
in-degree sequence (Blath, Kadow and Ortgiese, Proposition 2.1 and equation (8)). -/
theorem configurationLaw_eq_multinomial_mixture :
    configurationLaw n = Measure.sum (fun d : Fin n → ℕ =>
      inDegreePMF n d • fixedDegreeLaw n d) := by
  rw [configurationLaw_eq]
  ext s hs
  rw [Measure.sum_apply _ hs]
  let g : Pedigree n → Fin n → ℕ := Pedigree.inDegree
  have hm (d : Fin n → ℕ) : inDegreePMF n d = law n (g ⁻¹' {d}) := by
    rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton d),
      ← (inDegree_hasLaw_multinomial n).map_eq,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton d)]
  simp only [smul_apply, smul_eq_mul, hm]
  have h (d : Fin n → ℕ) :
      law n (g ⁻¹' {d}) * fixedDegreeLaw n d s = (law n).restrict s (g ⁻¹' {d}) := by
    rw [mul_comm]
    change ProbabilityTheory.cond (law n) (g ⁻¹' {d}) s * law n (g ⁻¹' {d}) = _
    rw [cond_mul_eq_inter MeasurableSet.of_discrete s (law n),
      Measure.restrict_apply MeasurableSet.of_discrete]
  simp only [h]
  have hsum := tsum_measure_preimage_singleton (μ := (law n).restrict s)
    (Set.to_countable (Set.univ : Set (Fin n → ℕ))) (f := g)
    (fun _ _ => MeasurableSet.of_discrete)
  have he := (Equiv.Set.univ (Fin n → ℕ)).tsum_eq
    (fun d => (law n).restrict s (g ⁻¹' {d}))
  exact (by simpa [Set.preimage_univ] using hsum.symm :
    law n s = ∑' d : (Set.univ : Set (Fin n → ℕ)), (law n).restrict s (g ⁻¹' {d.val})).trans he

end Domains.Biology.PopulationGenetics.CyclicalPedigree
