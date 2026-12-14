/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Intergap lengths and the neutral indel histogram -/

@[expose] public section

namespace WantedExt.Biology.GeometricIntergapLengthsWanted

open MeasureTheory ProbabilityTheory

/-- Number of homologous sites before the first indel at or after `start`, where
`X n ω = true` means an indel at site `n`. The value on paths with no subsequent
indel is zero; `geometric_intergap_lengths` states that these paths have probability zero. -/
noncomputable def intergapLength {Ω : Type*} (X : ℕ → Ω → Bool) (start : ℕ)
    (ω : Ω) : ℕ :=
  (hittingAfter (fun n => X (start + n)) {true} 0 ω).untopD 0

/-- The neutral-model intergap-length histogram `neutralHistogram C ρ ℓ = C * (1 - ρ) ^ ℓ` at
length `ℓ`, with scale `C` and per-site indel probability `ρ ∈ [0, 1]`; this prediction is
distinct from an observed histogram. -/
def neutralHistogram (C : ℝ) (ρ : unitInterval) (ℓ : ℕ) : ℝ :=
  C * (1 - (ρ : ℝ)) ^ ℓ

/-- The number of nucleotides in ungapped segments of a histogram `H`: `Σ_{ℓ ≥ 1} ℓ * H ℓ`
(a `tsum`, so `0` when the series is not summable). -/
noncomputable def ungappedMass (H : ℕ → ℝ) : ℝ :=
  ∑' ℓ : ℕ, if 1 ≤ ℓ then (ℓ : ℝ) * H ℓ else 0

/-- The summand of the numerator of `intergapExcess`: `ℓ * (H ℓ - C * (1 - ρ) ^ ℓ)` for
`ℓ ≥ ℓmin`, and `0` below the cutoff. -/
def weightedExcess (H : ℕ → ℝ) (C : ℝ) (ρ : unitInterval) (ℓmin ℓ : ℕ) : ℝ :=
  if ℓmin ≤ ℓ then (ℓ : ℝ) * (H ℓ - neutralHistogram C ρ ℓ) else 0

/-- Net length-weighted excess of a histogram `H` over the neutral prediction
`C * (1 - ρ) ^ ℓ` at lengths `ℓ ≥ ℓmin`, divided by `ungappedMass H`: the statistic σ of
Lunter, Ponting and Hein (2006), which uses `ℓmin = 20` for human–mouse alignments. The value
is totalized: `0` when a series is not summable or `ungappedMass H = 0`. -/
noncomputable def intergapExcess (H : ℕ → ℝ) (C : ℝ) (ρ : unitInterval)
    (ℓmin : ℕ) : ℝ :=
  (∑' ℓ : ℕ, weightedExcess H C ρ ℓmin ℓ) / ungappedMass H

end WantedExt.Biology.GeometricIntergapLengthsWanted
end

namespace WantedExt.Biology.GeometricIntergapLengthsWanted
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped ENNReal

section Waiting
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}

private def word (X : ℕ → Ω → Bool) (s : ℕ) {k : ℕ} (b : Fin k → Bool) : Set Ω :=
  {ω | ∀ i, X (s + i.val) ω = b i}

private lemma word_meas (h : ∀ j, Measurable (X j)) (s : ℕ) {k : ℕ} (b : Fin k → Bool) :
    MeasurableSet (word X s b) := by
  have eq : word X s b = ⋂ i, X (s + i.val) ⁻¹' {b i} := by ext; simp [word]
  rw [eq]; exact MeasurableSet.iInter fun i => h _ (measurableSet_singleton _)

private noncomputable def letter (p : ℝ) (b : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (if b then p else 1 - p)

private lemma word_mass [IsProbabilityMeasure P] (h : ∀ j, Measurable (X j))
    (ind : iIndepFun X P) (p : ℝ) (rate : ∀ j, P.real {ω | X j ω = true} = p)
    (s : ℕ) {k : ℕ} (b : Fin k → Bool) : P (word X s b) = ∏ i, letter p (b i) := by
  have single (n : ℕ) (d : Bool) : P (X n ⁻¹' {d}) = letter p d := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change ENNReal.ofReal (P.real (X n ⁻¹' {d})) = _
    cases d with
    | true => exact congrArg ENNReal.ofReal (rate n)
    | false =>
      have f : X n ⁻¹' {false} = {ω | X n ω = true}ᶜ := by ext ω; cases H : X n ω <;> simp [H]
      rw [f, measureReal_compl (s := {ω | X n ω = true}) (h n (measurableSet_singleton true)),
        probReal_univ, rate]; rfl
  have indep := ind.precomp (g := fun i : Fin k => s + i.val)
    (fun i j e => Fin.ext (Nat.add_left_cancel e))
  have E := indep.measure_inter_preimage_eq_mul Finset.univ (sets := fun i => {b i})
    (fun _ _ => measurableSet_singleton _)
  simpa only [Finset.mem_univ, iInter_true, single, show word X s b = ⋂ i, X (s + i.val) ⁻¹' {b i}
    by ext; simp [word]] using E

-- A finite first-hit word has k failures followed by one success. It never includes
-- the no-hit path, even though the totalized length returns zero on that path.
private def first (k : ℕ) : Fin (k + 1) → Bool := Fin.snoc (fun _ => false) true
private noncomputable abbrev hit (X : ℕ → Ω → Bool) (s : ℕ) :=
  hittingAfter (fun n => X (s + n)) {true} 0

omit [MeasurableSpace Ω] in
private lemma hit_word (s k : ℕ) : {ω | hit X s ω = (k : WithTop ℕ)} = word X s (first k) := by
  ext ω
  change hit X s ω = (k : WithTop ℕ) ↔ ∀ i : Fin (k+1), X (s+i.val) ω = first k i
  rw [Fin.forall_fin_succ']
  simp only [first, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  constructor
  · intro eq
    have hk := hittingAfter_mem_set_of_ne_top (u := fun n => X (s+n)) (s := {true})
      (n := 0) (ω := ω) (show hit X s ω ≠ ⊤ by rw [eq]; exact WithTop.coe_ne_top)
    change X (s + (hit X s ω).untopA) ω = true at hk
    rw [eq] at hk
    refine ⟨fun i => ?_, hk⟩
    have lt : (i.val : WithTop ℕ) < hit X s ω := eq ▸ WithTop.coe_lt_coe.mpr i.isLt
    have no := notMem_of_lt_hittingAfter (u := fun n => X (s+n)) (s := {true}) lt (Nat.zero_le _)
    simpa using no
  · rintro ⟨before, last⟩
    refine le_antisymm (hittingAfter_le_of_mem (Nat.zero_le k) last) (le_of_not_gt ?_)
    intro lt; obtain ⟨j, hj, yes⟩ := hittingAfter_lt_iff.mp lt
    exact Bool.false_ne_true ((before ⟨j, hj.2⟩).symm.trans yes)

private lemma wait_from_words (s : ℕ) (ρ : unitInterval) (hp : 0 < (ρ : ℝ))
    (h : ∀ j, Measurable (X j)) [IsProbabilityMeasure P]
    (mass : ∀ k, P (word X s (first k)) = geometricMeasure ρ {k}) :
    (∀ᵐ ω ∂P, hit X s ω ≠ ⊤) ∧ HasLaw (intergapLength X s) (geometricMeasure ρ) P := by
  let E (k : ℕ) : Set Ω := word X s (first k)
  have U : {ω | hit X s ω ≠ ⊤} = ⋃ k, E k := by
    ext ω; simp only [E, ← hit_word, Set.mem_iUnion, Set.mem_ofPred_eq, WithTop.ne_top_iff_exists]
    exact exists_congr fun k => eq_comm
  have em (k : ℕ) : MeasurableSet (E k) := word_meas h _ _
  have dis : Pairwise (Function.onFun Disjoint E) := by
    intro j k ne; apply Set.disjoint_left.mpr; intro ω hj hk
    rw [show E j = {ω | hit X s ω = (j : WithTop ℕ)} from (hit_word s j).symm] at hj
    rw [show E k = {ω | hit X s ω = (k : WithTop ℕ)} from (hit_word s k).symm] at hk
    exact ne (WithTop.coe_injective (hj.symm.trans hk))
  have pn : ρ ≠ 0 := by rintro rfl; norm_num at hp
  have sum := hasSum_one_geometricMeasure pn
  have full : P (⋃ k, E k) = 1 := by
    rw [measure_iUnion dis em]
    simp_rw [show ∀ k, P (E k) = _ from mass, geometricMeasure_singleton pn]
    rw [← ENNReal.ofReal_tsum_of_nonneg (geometricMeasure_nonneg ρ) sum.summable, sum.tsum_eq,
      ENNReal.ofReal_one]
  have ae : ∀ᵐ ω ∂P, hit X s ω ≠ ⊤ := by
    apply (ae_iff_measure_eq (U ▸ (MeasurableSet.iUnion em).nullMeasurableSet)).mpr
    rw [U, full, measure_univ]
  have hm : Measurable (hit X s) := by
    apply measurable_to_countable'; intro k
    induction k using WithTop.recTopCoe with
    | top =>
      have eq : hit X s ⁻¹' {⊤} = (⋃ k, E k)ᶜ := by rw [← U]; ext; simp
      rw [eq]; exact (MeasurableSet.iUnion em).compl
    | coe k => change MeasurableSet {ω | hit X s ω = (k : WithTop ℕ)}
               rw [hit_word]; exact em k
  have hg : Measurable (intergapLength X s) := hm.untopD 0
  refine ⟨ae, hg.aemeasurable, Measure.ext_of_singleton fun k => ?_⟩
  rw [Measure.map_apply hg (measurableSet_singleton _), ← mass]
  apply measure_congr; filter_upwards [ae] with ω hw
  obtain ⟨j, ej⟩ := WithTop.ne_top_iff_exists.mp hw
  rw [← hit_word]; change ((hit X s ω).untopD 0 = k) ↔ (hit X s ω = (k : WithTop ℕ))
  rw [← ej]
  change (j = k) ↔ _
  exact WithTop.coe_eq_coe.symm

private lemma wait_laws [IsProbabilityMeasure P] (ρ : unitInterval) (hp : 0 < (ρ : ℝ))
    (h : ∀ j, Measurable (X j)) (ind : iIndepFun X P)
    (rate : ∀ j, P.real {ω | X j ω = true} = (ρ : ℝ)) :
    (∀ s, ∀ᵐ ω ∂P, hit X s ω ≠ ⊤) ∧
    (∀ s, HasLaw (intergapLength X s) (geometricMeasure ρ) P) ∧
    ∀ n, HasLaw (intergapLength X (n+1)) (geometricMeasure ρ) (cond P {ω | X n ω = true}) := by
  have pn : ρ ≠ 0 := by rintro rfl; norm_num at hp
  have atom (k : ℕ) : (∏ i, letter ρ (first k i)) = geometricMeasure ρ {k} := by
    rw [Fin.prod_univ_castSucc, geometricMeasure_singleton pn]
    simp [first, letter, ← ENNReal.ofReal_pow (sub_nonneg.mpr ρ.2.2),
      ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr ρ.2.2) k)]
  have base (s : ℕ) := wait_from_words s ρ hp h (P := P)
    (fun k => (word_mass h ind _ rate s (first k)).trans (atom k))
  refine ⟨fun s => (base s).1, fun s => (base s).2, fun n => ?_⟩
  -- Prefix the word with the conditioning success, then cancel exactly its mass.
  let A := {ω | X n ω = true}
  have ma : MeasurableSet A := h n (measurableSet_singleton true)
  have pa : P A = letter ρ true := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact congrArg ENNReal.ofReal (rate n)
  have pos : P A ≠ 0 := pa.trans_ne (ENNReal.ofReal_pos.mpr hp).ne'
  let : IsProbabilityMeasure (cond P A) := ⟨by rw [cond_apply ma, Set.inter_univ,
    ENNReal.inv_mul_cancel pos (measure_ne_top _ _)]⟩
  refine (wait_from_words (P := cond P A) (n+1) ρ hp h (fun k => ?_)).2
  have ei : A ∩ word X (n+1) (first k) = word X n (Fin.cons true (first k)) := by
    ext ω; simp only [word, A, Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ]
    simp only [Nat.add_right_comm n 1, Nat.add_assoc]
  rw [cond_apply ma, ei, word_mass h ind _ rate, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, ← pa, atom]
  exact ENNReal.inv_mul_cancel_left pos (measure_ne_top _ _)
end Waiting


private lemma weightedSum (ρ : unitInterval) (hp : 0 < (ρ : ℝ)) :
    HasSum (fun k : ℕ => (k : ℝ) * (1 - (ρ : ℝ)) ^ k)
      ((1 - (ρ : ℝ)) / (ρ : ℝ) ^ 2) := by
  have h : ‖1 - (ρ : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ρ.2.2)]; linarith
  simpa only [sub_sub_cancel] using hasSum_coe_mul_geometric_of_norm_lt_one h

private lemma gap_means {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℕ} {ρ : unitInterval} (hp : 0 < (ρ : ℝ)) (law : HasLaw Z (geometricMeasure ρ) P) :
    Integrable (fun ω => (Z ω : ℝ)) P ∧ Integrable (fun ω => (Z ω : ℝ) + 1) P ∧
    (∫ ω, (Z ω : ℝ) ∂P) = (1 - (ρ : ℝ)) / (ρ : ℝ) ∧
    (∫ ω, (Z ω : ℝ) + 1 ∂P) = 1 / (ρ : ℝ) := by
  have pn : ρ ≠ 0 := by rintro rfl; norm_num at hp
  have S : HasSum (fun n : ℕ => ((1 - (ρ : ℝ)) ^ n * ρ) • (n : ℝ))
      ((1 - (ρ : ℝ)) / ρ) := by
    convert (weightedSum ρ hp).mul_right (ρ : ℝ) using 1
    · funext n; simp only [smul_eq_mul]; ring
    · field_simp [hp.ne']
  have integr : Integrable (fun n : ℕ => (n : ℝ)) (geometricMeasure ρ) := by
    rw [integrable_geometricMeasure_iff pn]
    simpa only [smul_eq_mul, Real.norm_natCast] using S.summable
  have IZ : Integrable (fun ω => (Z ω : ℝ)) P := by
    rw [← law.map_eq] at integr
    exact (integrable_map_measure (by fun_prop) law.aemeasurable).mp integr
  have mean : (∫ ω, (Z ω : ℝ) ∂P) = (1 - (ρ : ℝ)) / ρ :=
    (law.integral_comp (f := fun n : ℕ => (n : ℝ)) (by fun_prop)).trans
      ((hasSum_integral_geometricMeasure pn integr).unique S)
  refine ⟨IZ, IZ.add (integrable_const 1), mean, ?_⟩
  rw [integral_add IZ (integrable_const 1), mean]; simp; field_simp [hp.ne']; ring

private lemma mass_eq (H : ℕ → ℝ) : ungappedMass H = ∑' k : ℕ, (k : ℝ) * H k := by
  unfold ungappedMass; congr 1; funext k; cases k <;> simp

private lemma neutral_summable (C : ℝ) (ρ : unitInterval) (hp : 0 < (ρ : ℝ)) :
    Summable (fun k : ℕ => (k : ℝ) * neutralHistogram C ρ k) := by
  refine ((weightedSum ρ hp).summable.mul_left C).congr (fun k => ?_)
  unfold neutralHistogram; ring

private lemma excess_summable (H : ℕ → ℝ) (hs : Summable (fun k : ℕ => (k : ℝ) * H k))
    (C : ℝ) (ρ : unitInterval) (hp : 0 < (ρ : ℝ)) (cut : ℕ) :
    Summable (weightedExcess H C ρ cut) := by
  refine ((hs.sub (neutral_summable C ρ hp)).indicator (Set.Ici cut)).congr (fun k => ?_)
  by_cases h : cut ≤ k <;> simp [Set.indicator, weightedExcess, h, mul_sub]

private lemma mixture_convex {m : ℕ} (w r : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, 0 < r i ∧ r i < 1) (k : ℕ) :
    (∑ i, w i * r i * (1 - r i) ^ (k + 1)) ^ 2 ≤
      (∑ i, w i * r i * (1 - r i) ^ k) * ∑ i, w i * r i * (1 - r i) ^ (k + 2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    exact mul_nonneg (mul_nonneg (hw i) (hr i).1.le) (pow_nonneg (sub_pos.mpr (hr i).2).le _)
  · intro i _
    exact mul_nonneg (mul_nonneg (hw i) (hr i).1.le) (pow_nonneg (sub_pos.mpr (hr i).2).le _)
  · intro i _; apply le_of_eq; simp only [pow_succ]; ring

/-- Independent measurable indel indicators with the same positive probability `ρ`
give geometric intergap lengths, with survival probability `p = 1 - ρ`. This holds
both from each fixed starting site and after conditioning on an indel immediately
before it. Indel lengths and insertion/deletion labels impose no further hypotheses.
Mathlib's geometric parameter is the indel probability, not the survival probability.
In particular, length zero records an immediate indel and has probability `ρ`.
The zero-rate infinite-waiting case is excluded; rate one is permitted for the law
and means, while log-linearity requires `ρ < 1` and a positive fitted scale.

The mean number of intervening homologous sites is `(1 - ρ) / ρ`; counting the next
indel as well gives mean distance `1 / ρ`, so the counting offset is exactly one.
The neutral prediction is a scaled probability histogram and is log-linear.
For nonnegative observed counts with summable length-weighted counts and positive
total mass, the excess numerator is summable at every cutoff and its denominator
counts all positive lengths. For `ρ < 1` the exact neutral prediction has positive mass and
zero excess at every cutoff.
Finite mixtures with nonnegative weights, not all zero, and rates in `(0, 1)` are
log-convex: `f (ℓ + 1) ^ 2 ≤ f ℓ * f (ℓ + 2)`. Mixture weights need not be normalized,
and mixture parameters are quantified independently of the single-rate model.

Source: G. Lunter, C. P. Ponting and J. Hein, "Genome-wide identification of human
functional DNA using a neutral indel model" (2006), Results, "The Neutral Indel
Model" and "Accounting for Indel Rate Variation", and Materials and Methods,
"Intergap length histograms", https://doi.org/10.1371/journal.pcbi.0020005. -/
public theorem geometric_intergap_lengths {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Bool)
    (ρ : unitInterval) (hρ : 0 < (ρ : ℝ)) (C : ℝ) (hC : 0 < C)
    (hmeas : ∀ n : ℕ, Measurable (X n)) (hindep : iIndepFun X P)
    (hrate : ∀ n : ℕ, P.real {ω | X n ω = true} = (ρ : ℝ)) :
    (∀ start : ℕ, ∀ᵐ ω ∂P,
      hittingAfter (fun n => X (start + n)) {true} 0 ω ≠ ⊤) ∧
    (∀ start : ℕ, HasLaw (intergapLength X start) (geometricMeasure ρ) P) ∧
    (∀ n : ℕ, HasLaw (intergapLength X (n + 1)) (geometricMeasure ρ)
      (cond P {ω | X n ω = true})) ∧
    (∀ start ℓ : ℕ,
      P.real {ω | intergapLength X start ω = ℓ} = (ρ : ℝ) * (1 - (ρ : ℝ)) ^ ℓ) ∧
    (∀ start : ℕ,
      Integrable (fun ω => (intergapLength X start ω : ℝ)) P ∧
      Integrable (fun ω => (intergapLength X start ω : ℝ) + 1) P ∧
      (∫ ω, (intergapLength X start ω : ℝ) ∂P) = (1 - (ρ : ℝ)) / (ρ : ℝ) ∧
      (∫ ω, (intergapLength X start ω : ℝ) + 1 ∂P) = 1 / (ρ : ℝ)) ∧
    (∀ start ℓ : ℕ, neutralHistogram C ρ ℓ =
      (C / (ρ : ℝ)) * P.real {ω | intergapLength X start ω = ℓ}) ∧
    ((ρ : ℝ) < 1 → ∀ ℓ : ℕ,
      0 < neutralHistogram C ρ ℓ ∧
      Real.log (neutralHistogram C ρ ℓ) =
        Real.log C + (ℓ : ℝ) * Real.log (1 - (ρ : ℝ))) ∧
    (∀ (H : ℕ → ℝ) (ℓmin : ℕ), (∀ ℓ : ℕ, 0 ≤ H ℓ) →
      Summable (fun ℓ : ℕ => (ℓ : ℝ) * H ℓ) →
      0 < (∑' ℓ : ℕ, (ℓ : ℝ) * H ℓ) →
      Summable (weightedExcess H C ρ ℓmin) ∧
      ungappedMass H = (∑' ℓ : ℕ, (ℓ : ℝ) * H ℓ) ∧ 0 < ungappedMass H) ∧
    ((ρ : ℝ) < 1 →
      0 < ungappedMass (neutralHistogram C ρ) ∧
      ∀ ℓmin : ℕ, intergapExcess (neutralHistogram C ρ) C ρ ℓmin = 0) ∧
    (∀ (m : ℕ) (w r : Fin m → ℝ), (∀ i, 0 ≤ w i) →
      (∃ i, 0 < w i) → (∀ i, 0 < r i ∧ r i < 1) →
      let f : ℕ → ℝ := fun ℓ => ∑ i : Fin m, w i * r i * (1 - r i) ^ ℓ
      ∀ ℓ : ℕ, f (ℓ + 1) ^ 2 ≤ f ℓ * f (ℓ + 2)) := by
  obtain ⟨finite, law, after⟩ := wait_laws ρ hρ hmeas hindep hrate
  have pn : ρ ≠ 0 := by rintro rfl; norm_num at hρ
  have pm (s k : ℕ) : P.real {ω | intergapLength X s ω = k} =
      (ρ : ℝ) * (1 - (ρ : ℝ)) ^ k := by
    rw [(law s).measureReal_eq (p := fun n => n = k) (measurableSet_singleton k)]
    change (geometricMeasure ρ).real {k} = _
    rw [geometricMeasure_real_singleton pn, mul_comm]
  refine ⟨finite, law, after, pm, fun s => gap_means hρ (law s), ?_, ?_, ?_, ?_, ?_⟩
  · intro s k; rw [pm, neutralHistogram]; field_simp [hρ.ne']
  · intro hr k; have hq := sub_pos.mpr hr
    refine ⟨mul_pos hC (pow_pos hq k), ?_⟩
    rw [neutralHistogram, Real.log_mul hC.ne' (pow_pos hq k).ne', Real.log_pow]
  · intro H cut _ hs hpos
    exact ⟨excess_summable H hs C ρ hρ cut, mass_eq H, mass_eq H ▸ hpos⟩
  · intro hr; rw [mass_eq]
    refine ⟨(neutral_summable C ρ hρ).tsum_pos (fun k => ?_) 1 ?_, ?_⟩
    · unfold neutralHistogram; have hq := sub_nonneg.mpr ρ.2.2; positivity
    · simpa [neutralHistogram] using mul_pos hC (sub_pos.mpr hr)
    · intro cut; simp [intergapExcess, weightedExcess]
  · intro m w r hw _ hr; exact mixture_convex w r hw hr

end WantedExt.Biology.GeometricIntergapLengthsWanted
