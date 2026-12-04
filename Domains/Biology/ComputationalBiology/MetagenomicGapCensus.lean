/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomCircleArcs
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Tactic.LinearCombination
import MathlibExt.MeasureTheory.Measure.InclusionExclusion

/-!
# Gap census for a target genome in metagenomic sequencing

A metagenomic sample yields `N` reads; read `i` comes from the target species when its label
`b i` is `true`, the labels being independent with probability `p` (the target's relative
abundance in the read pool). The target's composite genome is circularised to a circle of
circumference `1`, and the target reads are arcs of length `a` with independent uniform starting
points (`readLaw`, built on `ProbabilityTheory.RandomCircleArcs.startLaw`). As in Stevens'
theorem, a gap of the target's coverage is counted by the target read it follows
(`targetGapCount`, via `ProbabilityTheory.RandomCircleArcs.IsGapAfter` among the target reads).

## Main definitions

* `labelLaw N p`: independent Bernoulli labels of the `N` reads.
* `readLaw N p`: the labels together with independent uniform starting points.
* `targetReads b`: the reads labelled as coming from the target.
* `targetGapCount a b x`: the number of target reads followed by a gap among the target reads.

## Main results

* `measureReal_setOf_forall_targetGap`: for `0 < a`, `k` specified reads are target reads
  followed by gaps with probability $p^k (1 - k a)^{k - 1} (1 - p k a)^{N - k}$ when $k a \le 1$.
* `measureReal_targetGapCount_eq` (gap census): for `0 < a < 1`, every `g` and
  $K = \min(N, \lfloor 1/a \rfloor)$,
  $$P(G = g) = \sum_{k = g}^{K} (-1)^{k - g} \binom{k}{g} \binom{N}{k} p^k (1 - k a)^{k - 1}
    (1 - p k a)^{N - k}.$$
* `measureReal_targetCovered_eq`: for `0 < a < 1`, the target receives at least one read and is
  completely covered with probability $1 - (1 - p)^N - \sum_{g = 1}^{N} P(G = g)$.
* `measureReal_targetGapCount_one`: for `p = 1` the gap census is Stevens' theorem with `n = N`
  (`ProbabilityTheory.RandomCircleArcs.measureReal_gapCount_eq`).

## Implementation notes

Inclusion–exclusion (`MeasureTheory.measureReal_setOf_ncard_eq`) reduces the gap census to the
probability that specified reads are target reads followed by gaps. Conditioning on the labels,
this is the probability of Stevens' window event among the target reads
(`ProbabilityTheory.RandomCircleArcs.startLaw_setOf_forall_isGapAfter`), and the sum over the
labels of the other reads is a binomial expansion. For `g = 0` the event `G = 0` also contains
the samples with no target read.

## References

* M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA
  sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67
  (2013) 1141–1161, Sections 2.1, 2.2 and 4.1.
-/

noncomputable section

namespace Domains.Biology.ComputationalBiology.MetagenomicGapCensus

open MeasureTheory Set ProbabilityTheory ProbabilityTheory.RandomCircleArcs

variable {N : ℕ}

@[expose] public section

/-- **Source labels of the reads.** For `N` reads and a target abundance `p ∈ [0, 1]`,
`labelLaw N p` is the law of the labels `b : Fin N → Bool`, read `i` coming from the target
species when `b i = true`: the labels are independent and `b i = true` with probability `p`
(the Bernoulli law `bernoulliMeasure true false p`).

Source: M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA
sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67
(2013) 1141–1161, Section 4.1 (each read independently represents the
target species with Bernoulli probability `α`). -/
def labelLaw (N : ℕ) (p : unitInterval) : Measure (Fin N → Bool) :=
  Measure.pi fun _ => bernoulliMeasure true false p

/-- **Law of a metagenomic read sample.** The labels `b` have law `labelLaw N p` and, independently
of them, the starting points `x : Fin N → ℝ` of the reads on the circularised target genome of
length `1` are independent and uniform on `[0, 1)` (`startLaw (Fin N)`). Only the starting points
of target reads enter the gap count.

Source: M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA
sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67
(2013) 1141–1161, Sections 2.1 and 4.1 (reads drawn from the target with
probability `α` and covering a fraction `φ` of its composite genome, combined with Stevens'
model). -/
def readLaw (N : ℕ) (p : unitInterval) : Measure ((Fin N → Bool) × (Fin N → ℝ)) :=
  (labelLaw N p).prod (startLaw (Fin N))

/-- **Target reads.** The reads whose label says that they come from the target species. -/
def targetReads (b : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun i => b i = true

/-- **Number of gaps in the target.** For read length `a` (as a fraction of the target genome),
labels `b` and starting points `x`, `targetGapCount a b x` is the number of target reads that are
followed by a gap among the target reads (`IsGapAfter a (targetReads b) x i`), the count of gaps
of the target's coverage used by Stevens' theorem. With no target read it is `0`.

Source: M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA
sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67
(2013) 1141–1161, Section 2.1, Theorem 1 (the number `B` of sequence gaps in
the target species' composite genome). -/
def targetGapCount (a : ℝ) (b : Fin N → Bool) (x : Fin N → ℝ) : ℕ :=
  {i | b i = true ∧ IsGapAfter a (targetReads b) x i}.ncard

end

public section

instance (p : unitInterval) : IsProbabilityMeasure (labelLaw N p) := by
  unfold labelLaw; infer_instance

instance (p : unitInterval) : IsProbabilityMeasure (readLaw N p) := by
  unfold readLaw; infer_instance

/-- **Probability of one labelling.** Under `labelLaw N p`, the labels `b` have probability
equal to the product over the reads of `p` for a target read and `1 - p` for any other read. -/
lemma labelLaw_real_singleton (p : unitInterval) (b : Fin N → Bool) :
    (labelLaw N p).real {b} = ∏ i, if b i then (p : ℝ) else 1 - p := by
  rw [labelLaw, ← Set.univ_pi_singleton b, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← measureReal_def]
  cases b i
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp)
      (by simp)]
    simp
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) (by simp)
      (by simp)]
    simp

end

private lemma measurableSet_of_sections {E : Set ((Fin N → Bool) × (Fin N → ℝ))}
    (hE : ∀ b, MeasurableSet (Prod.mk b ⁻¹' E)) : MeasurableSet E := by
  have : E = ⋃ b, ({b} : Set (Fin N → Bool)) ×ˢ (Prod.mk b ⁻¹' E) := by
    ext ⟨b, x⟩; simp
  rw [this]
  exact MeasurableSet.iUnion fun b => (measurableSet_singleton b).prod (hE b)

public section

/-- **Conditioning on the labels.** For an event `E` whose sections `{x | (b, x) ∈ E}` are
measurable, its probability under `readLaw N p` is the average over the labels of the probability
of the section under the uniform starting points. -/
lemma readLaw_real_eq_sum (p : unitInterval) {E : Set ((Fin N → Bool) × (Fin N → ℝ))}
    (hE : ∀ b, MeasurableSet (Prod.mk b ⁻¹' E)) :
    (readLaw N p).real E = ∑ b, (∏ i, if b i then (p : ℝ) else 1 - p) *
      (startLaw (Fin N)).real (Prod.mk b ⁻¹' E) := by
  rw [measureReal_def, readLaw, Measure.prod_apply (measurableSet_of_sections hE),
    lintegral_fintype, ENNReal.toReal_sum (fun b _ => ENNReal.mul_ne_top (measure_ne_top _ _)
      (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ENNReal.toReal_mul, mul_comm, ← measureReal_def, ← measureReal_def,
    labelLaw_real_singleton]

end

private lemma sum_target (I : Finset (Fin N)) (hI : I.Nonempty) (p m : ℝ) :
    ∑ b : Fin N → Bool, (∏ i, if b i then p else 1 - p) *
      (if I ⊆ targetReads b then m ^ ((targetReads b).card - 1) else 0) =
        p ^ I.card * m ^ (I.card - 1) * (p * m + (1 - p)) ^ (N - I.card) := by
  set f : Fin N → Bool → ℝ := fun i v =>
    if i ∈ I then (if v then p else 0) else (if v then p * m else 1 - p) with hf
  have hA : ∀ b : Fin N → Bool, (∏ i, if b i then p else 1 - p) *
      (if I ⊆ targetReads b then m ^ ((targetReads b).card - 1) else 0) =
        m ^ (I.card - 1) * ∏ i, f i (b i) := by
    intro b
    by_cases h : I ⊆ targetReads b
    · rw [ite_eq_left h]
      have hpt : ∀ i, f i (b i) = (if b i then p else 1 - p) *
          (if i ∉ I ∧ b i = true then m else 1) := by
        intro i
        by_cases hi : i ∈ I
        · have : b i = true := by simpa [targetReads] using h hi
          simp [hf, hi, this]
        · cases b i <;> simp [hf, hi]
      simp_rw [hpt]
      have hprod : ∏ x, (if x ∉ I ∧ b x = true then m else 1) =
          m ^ (Finset.univ.filter fun i => i ∉ I ∧ b i = true).card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rw [Finset.prod_mul_distrib, hprod]
      have hcard : (Finset.univ.filter fun i => i ∉ I ∧ b i = true).card =
          (targetReads b).card - I.card := by
        have hu : targetReads b = I ∪ (Finset.univ.filter fun i => i ∉ I ∧ b i = true) := by
          ext i
          by_cases hi : i ∈ I
          · simp [hi, show b i = true by simpa [targetReads] using h hi, targetReads]
          · simp [hi, targetReads]
        rw [hu, Finset.card_union_of_disjoint
          (Finset.disjoint_left.2 fun i hi h' => (Finset.mem_filter.1 h').2.1 hi)]
        omega
      rw [hcard]
      have hk : 1 ≤ I.card := Finset.card_pos.2 hI
      have hle : I.card ≤ (targetReads b).card := Finset.card_le_card h
      rw [show (targetReads b).card - 1 = (I.card - 1) + ((targetReads b).card - I.card) by omega,
        pow_add]
      ring
    · rw [ite_eq_right h, mul_zero]
      obtain ⟨i, hi, hib⟩ := Finset.not_subset.1 h
      have : b i = false := by simpa [targetReads] using hib
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hf, hi, this]), mul_zero]
  simp_rw [hA]
  rw [← Finset.mul_sum, ← Fintype.prod_sum]
  have hsum : ∀ i, ∑ v, f i v = if i ∈ I then p else p * m + (1 - p) := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ I <;> simp [hf, hi]
  simp_rw [hsum]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun i => i ∈ I) = I := by ext; simp
  have h2 : (Finset.univ.filter fun i => i ∉ I).card = N - I.card := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), h1]
    simp
  rw [h1, h2]
  ring


private def targetEvent (a : ℝ) (i : Fin N) : Set ((Fin N → Bool) × (Fin N → ℝ)) :=
  {ω | ω.1 i = true ∧ IsGapAfter a (targetReads ω.1) ω.2 i}

private lemma measurableSet_targetEvent (a : ℝ) (i : Fin N) : MeasurableSet (targetEvent a i) := by
  refine measurableSet_of_sections fun b => ?_
  by_cases hb : b i = true
  · have : Prod.mk b ⁻¹' targetEvent a i = {x | IsGapAfter a (targetReads b) x i} := by
      ext x; simp [targetEvent, hb]
    rw [this]; exact measurableSet_setOf_isGapAfter a _ i
  · have : Prod.mk b ⁻¹' targetEvent a i = ∅ := by
      ext x; simp [targetEvent, hb]
    rw [this]; exact MeasurableSet.empty

private lemma readLaw_real_biInter (p : unitInterval) {a : ℝ} (ha : 0 < a) (J : Finset (Fin N)) :
    (readLaw N p).real (⋂ i ∈ J, targetEvent a i) =
      (p : ℝ) ^ J.card * (max (1 - J.card * a) 0) ^ (J.card - 1) *
        ((p : ℝ) * max (1 - J.card * a) 0 + (1 - p)) ^ (N - J.card) := by
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · subst hJ
    simp
  have hsec : ∀ b, Prod.mk b ⁻¹' (⋂ i ∈ J, targetEvent a i) =
      if J ⊆ targetReads b then {x | ∀ i ∈ J, IsGapAfter a (targetReads b) x i} else ∅ := by
    intro b
    ext x
    by_cases h : J ⊆ targetReads b
    · rw [ite_eq_left h]
      simp only [mem_preimage, mem_iInter, targetEvent, mem_ofPred_eq]
      exact ⟨fun H i hi => (H i hi).2, fun H i hi => ⟨by simpa [targetReads] using h hi, H i hi⟩⟩
    · rw [ite_eq_right h]
      simp only [mem_preimage, mem_iInter, targetEvent, mem_ofPred_eq, mem_empty_iff_false,
        iff_false, not_forall]
      obtain ⟨i, hi, hib⟩ := Finset.not_subset.1 h
      exact ⟨i, hi, fun H => hib (by simp [targetReads, H.1])⟩
  rw [readLaw_real_eq_sum p (fun b => by
    rw [hsec]; split_ifs
    · have : {x : Fin N → ℝ | ∀ i ∈ J, IsGapAfter a (targetReads b) x i} =
          ⋂ i ∈ J, {x | IsGapAfter a (targetReads b) x i} := by ext; simp
      rw [this]
      exact MeasurableSet.biInter J.countable_toSet fun i _ => measurableSet_setOf_isGapAfter a _ i
    · exact MeasurableSet.empty)]
  have : ∀ b : Fin N → Bool, (startLaw (Fin N)).real (Prod.mk b ⁻¹' (⋂ i ∈ J, targetEvent a i)) =
      if J ⊆ targetReads b then (max (1 - J.card * a) 0) ^ ((targetReads b).card - 1) else 0 := by
    intro b
    rw [hsec]
    split_ifs with h
    · rw [measureReal_def, startLaw_setOf_forall_isGapAfter ha h, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal']
    · simp
  simp_rw [this]
  exact sum_target J hJ _ _

public section

/-- **Specified reads that are target reads followed by gaps.** For `0 < a` and a set `J` of
`k` reads, the probability that every read of `J` is a target read followed by a gap among the
target reads is $p^k m^{k - 1} (p m + 1 - p)^{N - k}$ with $m = \max(1 - k a, 0)$: for
$k a \le 1$ this is $p^k (1 - k a)^{k - 1} (1 - p k a)^{N - k}$. For `J = ∅` it is `1`. -/
theorem measureReal_setOf_forall_targetGap (p : unitInterval) {a : ℝ} (ha : 0 < a)
    (J : Finset (Fin N)) :
    (readLaw N p).real {ω | ∀ i ∈ J, ω.1 i = true ∧ IsGapAfter a (targetReads ω.1) ω.2 i} =
      (p : ℝ) ^ J.card * (max (1 - J.card * a) 0) ^ (J.card - 1) *
        ((p : ℝ) * max (1 - J.card * a) 0 + (1 - p)) ^ (N - J.card) := by
  rw [← readLaw_real_biInter p ha J]
  congr 1
  ext ω
  simp [targetEvent]

/-- **Gap census for a target genome.** Let `0 < a < 1` be the read length as a fraction of the
target genome, `p` the target abundance and $K = \min(N, \lfloor 1/a \rfloor)$. The number $G$
of gaps in the target (`targetGapCount`) satisfies, for every `g`,

$$P(G = g) = \sum_{k = g}^{K} (-1)^{k - g} \binom{k}{g} \binom{N}{k}\, p^k (1 - k a)^{k - 1}
  (1 - p k a)^{N - k},$$

where for `k = 0` the factor $(1 - k a)^{k - 1}$ is `1`; for `g = 0` the event includes the
samples with no target read.

Source: M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA
sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67
(2013) 1141–1161, Section 2.1, Theorem 1 (with $\binom{R}{k}\binom{R-k}{\beta-k} =
\binom{R}{\beta}\binom{\beta}{k}$), proved in Section 4.1 by conditioning Stevens' theorem on
the number of target reads. -/
theorem measureReal_targetGapCount_eq (p : unitInterval) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (g : ℕ) :
    (readLaw N p).real {ω | targetGapCount a ω.1 ω.2 = g} =
      ∑ k ∈ Finset.Icc g (min N ⌊1 / a⌋₊), (-1 : ℝ) ^ (k - g) * (k.choose g : ℝ) *
        (N.choose k : ℝ) * (p : ℝ) ^ k * (1 - k * a) ^ (k - 1) * (1 - p * k * a) ^ (N - k) := by
  have hie := measureReal_setOf_ncard_eq (readLaw N p) (targetEvent a)
    (measurableSet_targetEvent a) g
  rw [show {ω : (Fin N → Bool) × (Fin N → ℝ) | targetGapCount a ω.1 ω.2 = g} =
    {ω | {i | ω ∈ targetEvent a i}.ncard = g} from rfl, hie]
  simp_rw [readLaw_real_biInter p ha]
  rw [Finset.sum_filter]
  set F : ℕ → ℝ := fun m => if g ≤ m then (-1 : ℝ) ^ (m - g) * (m.choose g : ℝ) *
    ((p : ℝ) ^ m * (max (1 - m * a) 0) ^ (m - 1) *
      ((p : ℝ) * max (1 - m * a) 0 + (1 - p)) ^ (N - m)) else 0 with hF
  rw [Finset.sum_congr rfl (fun J _ => (show _ = F J.card from rfl)),
    Finset.sum_powerset_apply_card F, Finset.card_univ, Fintype.card_fin]
  have hK1 : 1 ≤ ⌊1 / a⌋₊ := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ ha]; linarith
  have hterm : ∀ k ∈ Finset.range (N + 1), N.choose k • F k =
      if k ∈ Finset.Icc g (min N ⌊1 / a⌋₊) then (-1 : ℝ) ^ (k - g) * (k.choose g : ℝ) *
        (N.choose k : ℝ) * (p : ℝ) ^ k * (1 - k * a) ^ (k - 1) * (1 - p * k * a) ^ (N - k)
      else 0 := by
    intro k hk
    have hkN : k ≤ N := by simp at hk; omega
    rw [nsmul_eq_mul, hF]
    dsimp only
    by_cases hg : g ≤ k
    · rw [ite_eq_left hg]
      by_cases hkK : k ≤ ⌊1 / a⌋₊
      · rw [ite_eq_left (Finset.mem_Icc.2 ⟨hg, le_min hkN hkK⟩)]
        have hka : (k : ℝ) * a ≤ 1 := by
          have := (Nat.le_floor_iff (by positivity)).1 hkK
          rw [le_div_iff₀ ha] at this; linarith
        rw [max_eq_left (by linarith)]
        ring
      · rw [ite_eq_right (fun h => hkK ((Finset.mem_Icc.1 h).2.trans (min_le_right _ _)))]
        have hka : 1 < (k : ℝ) * a := by
          have := Nat.lt_of_floor_lt (not_le.1 hkK)
          rw [div_lt_iff₀ ha] at this; linarith
        rw [max_eq_right (by linarith), zero_pow (by omega)]
        ring
    · rw [ite_eq_right hg, ite_eq_right (fun h => hg (Finset.mem_Icc.1 h).1), mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, le_min_iff]
  omega


end

private lemma measurableSet_targetGapCount (a : ℝ) (g : ℕ) :
    MeasurableSet {ω : (Fin N → Bool) × (Fin N → ℝ) | targetGapCount a ω.1 ω.2 = g} := by
  refine measurableSet_of_sections fun b => ?_
  have : Prod.mk b ⁻¹' {ω : (Fin N → Bool) × (Fin N → ℝ) | targetGapCount a ω.1 ω.2 = g} =
      ⋃ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => S.card = g),
        {x | ∀ i, (i ∈ S ↔ b i = true ∧ IsGapAfter a (targetReads b) x i)} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, targetGapCount, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_iUnion, exists_prop]
    constructor
    · intro h
      classical
      refine ⟨Finset.univ.filter fun i => b i = true ∧ IsGapAfter a (targetReads b) x i, ?_, ?_⟩
      · rw [← h, ← Set.ncard_coe_finset]; congr 1; ext; simp
      · intro i; simp
    · rintro ⟨S, hS, hiff⟩
      rw [← hS, ← Set.ncard_coe_finset]
      congr 1; ext i; simp [hiff i]
  rw [this]
  refine MeasurableSet.biUnion (Set.to_countable _) fun S _ => ?_
  have : {x : Fin N → ℝ | ∀ i, (i ∈ S ↔ b i = true ∧ IsGapAfter a (targetReads b) x i)} =
      ⋂ i, {x | (i ∈ S ↔ b i = true ∧ IsGapAfter a (targetReads b) x i)} := by ext; simp
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hS : i ∈ S <;> by_cases hb : b i = true
  · have : {x : Fin N → ℝ | (i ∈ S ↔ b i = true ∧ IsGapAfter a (targetReads b) x i)} =
        {x | IsGapAfter a (targetReads b) x i} := by ext; simp [hS, hb]
    rw [this]; exact measurableSet_setOf_isGapAfter a _ i
  · have : {x : Fin N → ℝ | (i ∈ S ↔ b i = true ∧ IsGapAfter a (targetReads b) x i)} = ∅ := by
      ext; simp [hS, hb]
    rw [this]; exact MeasurableSet.empty
  · have : {x : Fin N → ℝ | (i ∈ S ↔ b i = true ∧ IsGapAfter a (targetReads b) x i)} =
        {x | IsGapAfter a (targetReads b) x i}ᶜ := by ext; simp [hS, hb]
    rw [this]; exact (measurableSet_setOf_isGapAfter a _ i).compl
  · have : {x : Fin N → ℝ | (i ∈ S ↔ b i = true ∧ IsGapAfter a (targetReads b) x i)} = univ := by
      ext; simp [hS, hb]
    rw [this]; exact MeasurableSet.univ

private lemma targetGapCount_le (a : ℝ) (b : Fin N → Bool) (x : Fin N → ℝ) :
    targetGapCount a b x ≤ N := by
  unfold targetGapCount
  calc _ ≤ (Set.univ : Set (Fin N)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = N := by simp

public section

/-- **Complete coverage of the target.** For `0 < a < 1`, the probability that the target receives
at least one read and is completely covered by its reads is

$$1 - (1 - p)^N - \sum_{g = 1}^{N} P(G = g).$$

This is derived from Corollary 1 of the source, which takes complete coverage to be the event
$G = 0$, of probability $1 - \sum_{g = 1}^{N} P(G = g)$, and corrects it by subtracting
$(1 - p)^N$: the event $G = 0$ also holds the samples with no target read, of probability
$(1 - p)^N$, which have no gap although no part of the target is covered.

Source: M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA
sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67
(2013) 1141–1161, Section 2.2, Corollary 1 (complete coverage as `B = 0`), corrected by the
probability of the samples with no target read. -/
theorem measureReal_targetCovered_eq (p : unitInterval) {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (readLaw N p).real
        {ω | (∃ i, ω.1 i = true) ∧ CoversCircle a (targetReads ω.1) ω.2} =
      1 - (1 - (p : ℝ)) ^ N - ∑ g ∈ Finset.Icc 1 N,
        (readLaw N p).real {ω | targetGapCount a ω.1 ω.2 = g} := by
  set S : ℕ → Set ((Fin N → Bool) × (Fin N → ℝ)) :=
    fun g => {ω | targetGapCount a ω.1 ω.2 = g} with hS
  set Z : Set ((Fin N → Bool) × (Fin N → ℝ)) := {ω | ∀ i, ω.1 i = false} with hZ
  have hZS : Z ⊆ S 0 := by
    intro ω hω
    simp only [hS, mem_ofPred_eq, targetGapCount, Set.ncard_eq_zero (Set.toFinite _)]
    ext i
    simp [show ω.1 i = false from hω i]
  have hC : {ω : (Fin N → Bool) × (Fin N → ℝ) |
      (∃ i, ω.1 i = true) ∧ CoversCircle a (targetReads ω.1) ω.2} = S 0 \ Z := by
    ext ω
    simp only [hS, hZ, mem_ofPred_eq, mem_sdiff, not_forall, Bool.not_eq_false]
    constructor
    · rintro ⟨⟨i, hi⟩, hcov⟩
      refine ⟨?_, i, hi⟩
      have hne : (targetReads ω.1).Nonempty := ⟨i, by simp [targetReads, hi]⟩
      rw [coversCircle_iff ha ha1 hne] at hcov
      rw [targetGapCount, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      rintro j ⟨hj, hgap⟩
      exact hcov j (by simp [targetReads, hj]) hgap
    · rintro ⟨h0, i, hi⟩
      refine ⟨⟨i, hi⟩, ?_⟩
      have hne : (targetReads ω.1).Nonempty := ⟨i, by simp [targetReads, hi]⟩
      rw [coversCircle_iff ha ha1 hne]
      intro j hj hgap
      rw [targetGapCount, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem] at h0
      exact h0 j ⟨by simpa [targetReads] using hj, hgap⟩
  have hZmeas : MeasurableSet Z := measurableSet_of_sections fun b => by
    by_cases hb : ∀ i, b i = false
    · have : Prod.mk b ⁻¹' Z = univ := by ext; simp [hZ, hb]
      rw [this]; exact MeasurableSet.univ
    · have : Prod.mk b ⁻¹' Z = ∅ := by ext; simp [hZ, hb]
      rw [this]; exact MeasurableSet.empty
  have hZreal : (readLaw N p).real Z = (1 - (p : ℝ)) ^ N := by
    rw [readLaw_real_eq_sum p (fun b => (measurable_prodMk_left hZmeas))]
    rw [Finset.sum_eq_single (fun _ => false)]
    · have : Prod.mk (fun _ : Fin N => false) ⁻¹' Z = univ := by ext; simp [hZ]
      rw [this, measureReal_def, measure_univ, ENNReal.toReal_one]
      simp
    · intro b _ hb
      have : Prod.mk b ⁻¹' Z = ∅ := by
        ext x
        simp only [hZ, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        exact hb (funext h)
      rw [this, measureReal_empty, mul_zero]
    · simp
  have hsum : ∑ g ∈ Finset.range (N + 1), (readLaw N p).real (S g) = 1 := by
    rw [← measureReal_biUnion_finset]
    · have : (⋃ g ∈ Finset.range (N + 1), S g) = univ := by
        ext ω
        simp only [mem_iUnion, Finset.mem_range, mem_univ, iff_true, hS, mem_ofPred_eq]
        exact ⟨_, Nat.lt_succ_of_le (targetGapCount_le a ω.1 ω.2), rfl⟩
      rw [this, measureReal_def, measure_univ, ENNReal.toReal_one]
    · intro g _ g' _ hgg'
      exact Set.disjoint_left.2 fun ω h1 h2 => hgg' (h1.symm.trans h2)
    · exact fun g _ => measurableSet_targetGapCount a g
  rw [hC, measureReal_sdiff hZS hZmeas, hZreal]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)] at hsum
  have : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by ext; simp
  rw [this] at hsum
  linarith

/-- **The gap census for a pure target.** For `N ≥ 1` reads of length `a ∈ (0, 1)` that all come
from the target (`p = 1`), the number of gaps in the target has the law of Stevens' theorem with
`n = N` arcs (`ProbabilityTheory.RandomCircleArcs.measureReal_gapCount_eq`).

Source: M. C. Wendl, K. Kota, G. M. Weinstock and M. Mitreva, *Coverage theories for metagenomic DNA
sequencing based on a generalization of Stevens' theorem*, Journal of Mathematical Biology 67
(2013) 1141–1161, Section 2.1 (Stevens' original theorem is the special case
`α = 1` of Theorem 1). -/
theorem measureReal_targetGapCount_one (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (g : ℕ) :
    (readLaw N 1).real {ω | targetGapCount a ω.1 ω.2 = g} =
      (startLaw (Fin N)).real {x | gapCount a x = g} := by
  rw [measureReal_targetGapCount_eq 1 ha ha1, measureReal_gapCount_eq hN ha ha1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_Icc.1 hk
  have hkN : k ≤ N := hk'.2.trans (min_le_left _ _)
  have := Nat.choose_mul (n := N) (k := k) (s := g) hk'.1
  have h' : (N.choose k : ℝ) * (k.choose g : ℝ) =
      (N.choose g : ℝ) * ((N - g).choose (k - g) : ℝ) := by
    exact_mod_cast this
  simp only [Set.Icc.coe_one, one_pow, mul_one, one_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [Nat.cast_zero, zero_mul, sub_zero, one_pow]
    linear_combination (-1 : ℝ) ^ (0 - g) * h'
  · rw [show N - 1 = (k - 1) + (N - k) by omega, pow_add]
    linear_combination (-1 : ℝ) ^ (k - g) * (1 - k * a) ^ (k - 1) * (1 - k * a) ^ (N - k) * h'

end

end Domains.Biology.ComputationalBiology.MetagenomicGapCensus

end
