/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# A bounded signed iid mixture for finite exchangeable laws

An exchangeable sample need not be a positive mixture of iid laws. Here a finite alternating
sum over subsets of the coordinate indices gives an exact signed mixture. All single-site laws
in the construction are empirical distributions. No extension to longer samples is assumed.

Inclusion–exclusion cancels every resampling map that misses a coordinate, so only permutations
remain. On a uniformly permuted list of distinct labels, empirical distributions on differently
sized sub-samples have different support sizes. The parity of that size detects the sign of each
term, proving sharpness of the variation bound for this particular construction. A separate
test on the event that all labels are distinct gives a lower bound for *every* signed mixture.
-/

noncomputable section
open Finset MeasureTheory
open scoped ENNReal BigOperators
namespace ProbabilityTheory.FiniteExchangeability

variable {n : ℕ}

private lemma alt (s : Finset (Fin n)) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = if s = ∅ then 1 else 0 := by
  exact_mod_cast (Finset.sum_powerset_neg_one_pow_card (x := s))

private lemma permutation_sieve (F : (Fin n → Fin n) → ℝ) :
    ∑ t : Finset (Fin n), (-1 : ℝ) ^ t.card * ∑ g : Fin n → Fin n,
      (if ∀ i, g i ∉ t then F g else 0) = ∑ e : Equiv.Perm (Fin n), F e := by
  classical
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  have inner (g : Fin n → Fin n) :
      ∑ t : Finset (Fin n), (if ∀ i, g i ∉ t then (-1 : ℝ) ^ t.card * F g else 0) =
      if Function.Bijective g then F g else 0 := by
    let u := (univ.image g)ᶜ
    have filterEq : univ.filter (fun t : Finset (Fin n) ↦ ∀ i, g i ∉ t) = u.powerset := by
      ext t
      simp only [mem_filter, Finset.mem_univ, true_and, mem_powerset]
      constructor
      · intro hg j hj
        change j ∈ (univ.image g)ᶜ
        simp only [mem_compl, mem_image, Finset.mem_univ, true_and, not_exists]
        intro i he
        exact hg i (he ▸ hj)
      · intro h i hi
        exact (mem_compl.1 (h hi)) (mem_image_of_mem _ (mem_univ i))
    rw [← sum_filter, filterEq, ← sum_mul, alt]
    have H : u = ∅ ↔ Function.Bijective g := by
      rw [← Finite.surjective_iff_bijective]
      simp only [u, compl_eq_empty_iff]
      constructor
      · intro he j
        have hj : j ∈ univ.image g := he.symm ▸ mem_univ j
        simpa using hj
      · exact image_univ_of_surjective
    simp only [H, ite_mul, one_mul, zero_mul]
  simp_rw [inner]
  rw [← sum_filter]
  rw [sum_subtype (p := Function.Bijective) _ (fun _ => by simp) F]
  exact (Equiv.bijectiveEquiv.sum_comp (fun e : Equiv.Perm (Fin n) => F e))

variable {α : Type*} [MeasurableSpace α]

private def kept (t : Finset (Fin n)) : Finset (Fin n) := if t = univ then univ else tᶜ

private lemma kept_ne [NeZero n] (t : Finset (Fin n)) : (kept t).Nonempty := by
  by_cases h : t = univ
  · simp [kept, h]
  · simp [kept, h, Finset.nonempty_iff_ne_empty]

private def sampler [NeZero n] (t : Finset (Fin n)) : ProbabilityMeasure (Fin n) :=
  ⟨Measure.uniformOfFinset (kept t), ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, filter_true]
    exact ENNReal.div_self (by exact_mod_cast (kept_ne t).card_pos.ne') (ENNReal.natCast_ne_top _)⟩⟩

private def empirical [NeZero n] (t : Finset (Fin n)) (x : Fin n → α) : ProbabilityMeasure α :=
  ⟨(sampler t : Measure (Fin n)).map x, inferInstance⟩

private lemma measured_empirical [NeZero n] (t : Finset (Fin n)) :
    Measurable (empirical (α := α) t) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have eq (x : Fin n → α) : (empirical t x : Measure α) B =
      ∑ i ∈ kept t, ((kept t).card : ℝ≥0∞)⁻¹ * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x i) := by
    change ((Measure.uniformOfFinset (kept t)).map x) B = _
    rw [Measure.map_apply (measurable_of_finite x) hB, Measure.uniformOfFinset,
      FunLike.coe_sum, Finset.sum_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ ((measurable_of_finite x) hB)]
    rfl
  change Measurable (fun x : Fin n → α ↦ (empirical t x : Measure α) B)
  simp_rw [eq]
  fun_prop (disch := assumption)

private lemma measured_product :
    Measurable (fun ν : ProbabilityMeasure α ↦ Measure.pi fun _ : Fin n ↦ (ν : Measure α)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  simp only [Measure.pi_pi]
  apply Finset.measurable_prod
  intro i _
  exact (Measure.measurable_coe (hs i (Set.mem_univ _))).comp measurable_subtype_coe

private abbrev eventProb (B : Set (Fin n → α)) (ν : ProbabilityMeasure α) : ℝ :=
  (Measure.pi fun _ : Fin n ↦ (ν : Measure α)).real B

private lemma prob_meas {B : Set (Fin n → α)} (hB : MeasurableSet B) : Measurable (eventProb B) :=
  (Measure.measurable_coe hB).comp measured_product |>.ennreal_toReal

private lemma prob_integrable (ρ : Measure (ProbabilityMeasure α)) [IsFiniteMeasure ρ]
    {B : Set (Fin n → α)} (hB : MeasurableSet B) : Integrable (eventProb B) ρ := by
  apply Integrable.of_bound (prob_meas hB).aestronglyMeasurable 1
  filter_upwards with ν
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_le_one

private lemma singleton_prob [NeZero n] (t : Finset (Fin n)) (g : Fin n → Fin n) :
    (Measure.pi (fun _ : Fin n ↦ (sampler t : Measure (Fin n)))).real {g} =
    if ∀ i, g i ∈ kept t then ((kept t).card : ℝ)⁻¹ ^ n else 0 := by
  classical
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  change (∏ i, ((Measure.uniformOfFinset (kept t)) {g i}).toReal) = _
  simp only [Measure.uniformOfFinset_apply_singleton, apply_ite ENNReal.toReal,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_zero]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [hi])

private lemma sampled_event [NeZero n] (t : Finset (Fin n)) (x : Fin n → α) {B : Set (Fin n → α)}
    (hB : MeasurableSet B) :
    (tᶜ.card : ℝ) ^ n * eventProb B (empirical t x) =
      ∑ g : Fin n → Fin n, if ∀ i, g i ∉ t then B.indicator (fun _ ↦ (1 : ℝ)) (x ∘ g) else 0 := by
  classical
  by_cases h : t = univ
  · subst t
    simp [NeZero.ne n]
  let π := Measure.pi fun _ : Fin n ↦ (sampler t : Measure (Fin n))
  have push : π.map (fun g ↦ x ∘ g) = Measure.pi fun _ : Fin n ↦ (empirical t x : Measure α) :=
    Measure.pi_map_pi (fun _ ↦ (measurable_of_finite x).aemeasurable)
  let S := univ.filter fun g : Fin n → Fin n ↦ x ∘ g ∈ B
  have seteq : (fun g : Fin n → Fin n ↦ x ∘ g) ⁻¹' B = (S : Set _) := by
    ext g
    simp [S]
  rw [eventProb, ← push, map_measureReal_apply (measurable_of_finite _) hB, seteq,
    ← sum_measureReal_singleton]
  simp only [π, singleton_prob, kept, ite_eq_right h]
  rw [sum_filter, mul_sum]
  apply sum_congr rfl
  intro g _
  have hn : tᶜ.Nonempty := by simpa [Finset.nonempty_iff_ne_empty] using h
  have nn : (tᶜ.card : ℝ) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
  simp only [mem_compl]
  by_cases mem : x ∘ g ∈ B <;> by_cases hg : ∀ i, g i ∉ t <;> simp [mem, hg, nn, Set.indicator]

private def weight (t : Finset (Fin n)) : ℝ := (-1) ^ t.card * (tᶜ.card : ℝ) ^ n / n.factorial

private lemma polar [NeZero n] (x : Fin n → α) {B : Set (Fin n → α)} (hB : MeasurableSet B) :
    ∑ t, weight t * eventProb B (empirical t x) =
      (∑ e : Equiv.Perm (Fin n), B.indicator (fun _ ↦ (1 : ℝ)) (x ∘ e)) / n.factorial := by
  have sieve := permutation_sieve (fun g ↦ B.indicator (fun _ ↦ (1 : ℝ)) (x ∘ g))
  rw [← sieve, sum_div]
  apply sum_congr rfl
  intro t _
  rw [← sampled_event t x hB, weight]
  ring

private abbrev pushed [NeZero n] (μ : Measure (Fin n → α)) (t : Finset (Fin n)) :=
  μ.map (empirical t)

/-- **A signed directing measure from sub-samples.** For a law on $n>0$ coordinates, omit
each set $T$ of indices in turn. Take the law of the empirical probability measure on the
remaining $n-|T|$ observations with weight $(-1)^{|T|}(n-|T|)^n/n!$. The term with no
remaining coordinates has weight zero.

Source: S. Janson, T. Konstantopoulos and L. Yuan, *On a representation theorem for finitely
exchangeable random vectors*, [§3, pp. 5–7](https://arxiv.org/pdf/1410.1777v3#page=5),
for a signed construction using empirical laws. The alternating subset formula is defined here;
it is not their fixed-denominator construction. -/
public def directing [NeZero n] (μ : Measure (Fin n → α)) [IsFiniteMeasure μ] :
    SignedMeasure (ProbabilityMeasure α) := ∑ t, weight t • (pushed μ t).toSignedMeasure

private lemma integrate_bounded [NeZero n] (μ : Measure (Fin n → α)) [IsFiniteMeasure μ]
    (f : ProbabilityMeasure α → ℝ) (hf : Measurable f) (hb : ∀ ν, ‖f ν‖ ≤ 1) :
    (∫ᵛ ν, f ν ∂<•directing μ) = ∫ x, ∑ t, weight t * f (empirical t x) ∂μ := by
  have hint' (t : Finset (Fin n)) : Integrable f (pushed μ t) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  have hint (t : Finset (Fin n)) : Integrable (fun x ↦ f (empirical t x)) μ :=
    (hint' t).comp_measurable (measured_empirical t)
  rw [directing, VectorMeasure.integral_finsetSum_vectorMeasure, integral_finsetSum]
  · apply sum_congr rfl
    intro t _
    rw [VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_toSignedMeasure,
      smul_eq_mul, integral_const_mul]
    congr 1
    exact integral_map (measured_empirical t).aemeasurable hf.aestronglyMeasurable
  · intro t _
    exact (hint t).const_mul _
  · intro t _
    apply VectorMeasure.Integrable.smul_vectorMeasure
    simpa [VectorMeasure.Integrable] using hint' t

/-- **The mixture for an arbitrary finite law is its symmetrization.** For any finite measure
on $n>0$ observations, integrating an iid event probability against the sub-sample directing
measure gives the average of the original event masses over all coordinate permutations.

Source: Janson, Konstantopoulos and Yuan, [§3, pp. 5–7, (7)–(8)](https://arxiv.org/pdf/1410.1777v3#page=5),
for the orbit law from which they obtain a signed representation. The sub-sample formula
used here is different. -/
public theorem symmetrized_event [NeZero n] (μ : Measure (Fin n → α)) [IsFiniteMeasure μ]
    {B : Set (Fin n → α)} (hB : MeasurableSet B) :
    (∫ᵛ ν, (Measure.pi fun _ : Fin n ↦ (ν : Measure α)).real B ∂<•directing μ) =
    (∑ e : Equiv.Perm (Fin n), (μ.map (fun x ↦ x ∘ e)).real B) / n.factorial := by
  have b (ν : ProbabilityMeasure α) : ‖eventProb B ν‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [integrate_bounded μ _ (prob_meas hB) b]
  simp_rw [polar _ hB]
  rw [integral_div, integral_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro e _
    have he : Measurable (fun x : Fin n → α ↦ x ∘ e) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
    calc _ = ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) y ∂(μ.map (fun x ↦ x ∘ e)) :=
            (integral_map he.aemeasurable (measurable_const.indicator hB).aestronglyMeasurable).symm
         _ = _ := integral_indicator_one hB
  · intro i _
    refine Integrable.of_bound ?_ 1 ?_
    · exact ((measurable_const.indicator hB).comp
        (Measurable.of_eval fun j ↦ measurable_pi_apply (i j))).aestronglyMeasurable
    · filter_upwards with x
      by_cases h : x ∘ i ∈ B <;> simp [Set.indicator, h]

/-- **Signed de Finetti representation for finite exchangeable vectors.** On any measurable
state space, if a probability law on $n>0$ coordinates is invariant under all permutations,
its probability of every measurable event equals the signed integral of the iid product
probability of that event. The directing measure is on single-site probability measures.

Sources:
- E. T. Jaynes, [*Some applications and extensions of the de Finetti representation theorem*](https://bayes.wustl.edu/etj/articles/applications.pdf#page=13), for finite binary sequences.
- G. J. Kerns and G. J. Székely, [Theorem 1.1, p. 591](https://gwern.net/doc/statistics/bayes/2006-kerns.pdf#page=3), for signed representation on an arbitrary measurable space.
- S. Janson, T. Konstantopoulos and L. Yuan, [Theorem 1 and §3](https://arxiv.org/pdf/1410.1777v3#page=3), for a proof using inversion of a finite matrix. The directing measure here uses sub-samples instead. -/
public theorem signed_iid_representation [NeZero n] (μ : Measure (Fin n → α))
    [IsProbabilityMeasure μ]
    (hex : ∀ e : Equiv.Perm (Fin n), μ.map (fun x ↦ x ∘ e) = μ)
    {B : Set (Fin n → α)} (hB : MeasurableSet B) :
    μ.real B = ∫ᵛ ν, (Measure.pi fun _ : Fin n ↦ (ν : Measure α)).real B ∂<•directing μ := by
  rw [symmetrized_event μ hB]
  simp_rw [hex]
  simp [Fintype.card_perm, ne_of_gt (Nat.factorial_pos n)]

private lemma abs_weights : ∑ t : Finset (Fin n), |weight t| =
    (∑ j ∈ range (n + 1), (n.choose j : ℝ) * (j : ℝ) ^ n) / n.factorial := by
  classical
  have absw (t : Finset (Fin n)) : |weight t| = (tᶜ.card : ℝ) ^ n / n.factorial := by
    simp [weight, abs_div, abs_mul, abs_pow]
  simp_rw [absw]
  rw [← sum_div]
  congr 1
  have e := Equiv.sum_comp (Function.Involutive.toPerm (fun t : Finset (Fin n) ↦ tᶜ) compl_compl)
    (fun t : Finset (Fin n) ↦ (t.card : ℝ) ^ n)
  rw [show ∑ t : Finset (Fin n), (tᶜ.card : ℝ) ^ n = ∑ t : Finset (Fin n), (t.card : ℝ) ^ n from e]
  simpa [nsmul_eq_mul] using (Finset.sum_powerset_apply_card (x := (univ : Finset (Fin n)))
      (f := fun j ↦ (j : ℝ) ^ n))

/-- **Variation budget for a finite sample.** The total variation of the sub-sample directing
measure of any probability law is at most $\frac{1}{n!}\sum_{j=0}^n {n\choose j}j^n$.
The bound does not depend on the state space or on the law.

Sources:
- Janson, Konstantopoulos and Yuan, [§4.8](https://arxiv.org/pdf/1410.1777v3#page=10), ask about the variation of signed directing measures.
- S. Janson, [*Tensor norms on ordered normed spaces, polarization constants, and exchangeable distributions*, Theorem 7.1](https://arxiv.org/pdf/1811.02450#page=30), characterizes the best general bound when the representation may be chosen. The displayed bound concerns the specified sub-sample construction. -/
public theorem variation_directing_le [NeZero n] (μ : Measure (Fin n → α))
    [IsProbabilityMeasure μ] :
    (directing μ).variation.real Set.univ ≤
      (∑ j ∈ range (n + 1), (n.choose j : ℝ) * (j : ℝ) ^ n) / n.factorial := by
  classical
  have h := VectorMeasure.variation_finsetSum_le (univ : Finset (Finset (Fin n)))
    (fun t ↦ weight t • (pushed μ t).toSignedMeasure)
  have hv (t : Finset (Fin n)) : (weight t • (pushed μ t).toSignedMeasure).variation Set.univ =
      ENNReal.ofReal |weight t| := by
    rw [VectorMeasure.variation_smul, Measure.variation_toSignedMeasure, smul_apply, measure_univ]
    change (‖weight t‖₊ : ℝ≥0∞) * 1 = _
    rw [mul_one]
    exact Real.eNorm_eq_ofReal_abs _
  have en := h Set.univ
  rw [FunLike.coe_sum, Finset.sum_apply] at en
  simp_rw [hv] at en
  change ((directing μ).variation Set.univ).toReal ≤ _
  apply (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.ofReal_ne_top) en).trans_eq
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _)]
  exact abs_weights

/-- **Signed mixing characterizes finite exchangeability.** A probability law of a positive
finite number of observations on an arbitrary measurable space is permutation invariant if
and only if its probabilities are signed mixtures of iid product probabilities, using one
signed measure for all measurable events.

Sources:
- E. T. Jaynes, [*Some applications and extensions of the de Finetti representation theorem*](https://bayes.wustl.edu/etj/articles/applications.pdf#page=13), for finite binary sequences.
- G. J. Kerns and G. J. Székely, [Theorem 1.1, p. 591](https://gwern.net/doc/statistics/bayes/2006-kerns.pdf#page=3), for signed representation on an arbitrary measurable space.
- S. Janson, T. Konstantopoulos and L. Yuan, [Theorem 1 and §3](https://arxiv.org/pdf/1410.1777v3#page=3), for a proof using inversion of a finite matrix. The reverse implication follows by permutation invariance of each product law. -/
public theorem exchangeable_iff_signed_iid [NeZero n] (μ : Measure (Fin n → α))
    [IsProbabilityMeasure μ] :
    (∀ e : Equiv.Perm (Fin n), μ.map (fun x ↦ x ∘ e) = μ) ↔
      ∃ ξ : SignedMeasure (ProbabilityMeasure α), ∀ B : Set (Fin n → α), MeasurableSet B →
        μ.real B = ∫ᵛ ν, (Measure.pi fun _ : Fin n ↦ (ν : Measure α)).real B ∂<•ξ := by
  constructor
  · intro h
    exact ⟨directing μ, fun B hB ↦ signed_iid_representation μ h hB⟩
  · rintro ⟨ξ, h⟩ e
    let f (x : Fin n → α) := x ∘ e
    have mf : Measurable f := Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
    ext B hB
    rw [Measure.map_apply mf hB]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    change μ.real (f ⁻¹' B) = μ.real B
    rw [h _ (mf hB), h B hB]
    congr 1
    funext ν
    let M := Measure.pi fun _ : Fin n ↦ (ν : Measure α)
    have inv : M.map f = M :=
      (measurePreserving_arrowCongr' (fun _ : Fin n => (ν : Measure α))
        (fun _ : Fin n => (ν : Measure α)) e.symm (MeasurableEquiv.refl α)
        (fun _ => MeasurePreserving.id _)).map_eq
    change M.real (f ⁻¹' B) = M.real B
    rw [← map_measureReal_apply mf hB, inv]

private lemma distinct_prob (ν : ProbabilityMeasure (Fin n)) :
    eventProb {g : Fin n → Fin n | Function.Bijective g} ν =
      n.factorial * ∏ i : Fin n, (ν : Measure (Fin n)).real {i} := by
  classical
  let E := (univ : Finset (Equiv.Perm (Fin n))).map
    ⟨(fun e : Equiv.Perm (Fin n) ↦ (e : Fin n → Fin n)), DFunLike.coe_injective⟩
  have hE : {g : Fin n → Fin n | Function.Bijective g} = (E : Set _) := by
    ext g
    constructor
    · intro hg
      exact mem_map.2 ⟨Equiv.ofBijective g hg, mem_univ _, rfl⟩
    · intro hg
      obtain ⟨e, _, rfl⟩ := mem_map.1 hg
      exact e.bijective
  rw [eventProb, hE, ← sum_measureReal_singleton, Finset.sum_map]
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod,
    Function.Embedding.coeFn_mk]
  change (∑ e : Equiv.Perm (Fin n), ∏ i, (ν : Measure _).real {e i}) = _
  simp_rw [fun e : Equiv.Perm (Fin n) ↦ Equiv.prod_comp e (fun i ↦ (ν : Measure _).real {i})]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rfl

private lemma scaled_distinct (ν : ProbabilityMeasure (Fin n)) :
    ((n : ℝ) ^ n / n.factorial) * eventProb {g : Fin n → Fin n | Function.Bijective g} ν ≤ 1 := by
  let p (i : Fin n) := (ν : Measure (Fin n)).real {i}
  have hs : ∑ i, p i = 1 := by
    simpa [p] using sum_measureReal_singleton (μ := (ν : Measure (Fin n))) univ
  rw [distinct_prob]
  change _ * (n.factorial * ∏ i, p i) ≤ _
  rw [← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)]
  calc _ = ∏ i, ((n : ℝ) * p i) := by simp [prod_mul_distrib]
       _ ≤ ∏ i, Real.exp ((n : ℝ) * p i - 1) := by
        apply prod_le_prod₀
        · exact fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
        · intro i _
          simpa using Real.add_one_le_exp ((n : ℝ) * p i - 1)
       _ = 1 := by
         rw [← Real.exp_sum]
         simp [sum_sub_distrib, ← mul_sum, hs]

/-- **A variation lower bound for sampling distinct labels.** If all $n$ labels occur almost
surely in a sample of length $n$, every signed iid representation of its law has total
variation at least $2n^n/n!-1$ on the space of single-site laws.

Source: S. Janson, [Theorem 7.1 and (7.9)–(7.11)](https://arxiv.org/pdf/1811.02450#page=31), identifies the uniform permutation as extremal for optimal signed mixing. The displayed lower estimate here uses the event that all labels occur. -/
public theorem variation_ge_of_distinct (μ : Measure (Fin n → Fin n))
    [IsProbabilityMeasure μ]
    (hd : μ.real {g | Function.Bijective g} = 1) (ξ : SignedMeasure (ProbabilityMeasure (Fin n)))
    (h : ∀ B : Set (Fin n → Fin n), MeasurableSet B →
       μ.real B = ∫ᵛ ν, (Measure.pi fun _ : Fin n ↦ (ν : Measure (Fin n))).real B ∂<•ξ) :
    2 * ((n : ℝ) ^ n / n.factorial) - 1 ≤ ξ.variation.real Set.univ := by
  let D := {g : Fin n → Fin n | Function.Bijective g}
  let a := (n : ℝ) ^ n / n.factorial
  let : IsFiniteMeasure ξ.variation :=
    ξ.totalVariation_eq_variation ▸ inferInstanceAs (IsFiniteMeasure ξ.totalVariation)
  have hD : MeasurableSet D := Set.Finite.measurableSet (Set.toFinite _)
  have hmass : (∫ᵛ _ : ProbabilityMeasure (Fin n), (1 : ℝ) ∂<•ξ) = 1 := by
    simpa using (h Set.univ MeasurableSet.univ).symm
  have hdist : (∫ᵛ ν, eventProb D ν ∂<•ξ) = 1 := (h D hD).symm.trans hd
  let f (ν : ProbabilityMeasure (Fin n)) := (2 * a) * eventProb D ν - 1
  have eq : (∫ᵛ ν, f ν ∂<•ξ) = 2 * a - 1 := by
    change (∫ᵛ ν, (2 * a) • eventProb D ν - 1 ∂<•ξ) = _
    rw [VectorMeasure.integral_fun_sub, VectorMeasure.integral_fun_smul, hdist,
      hmass, smul_eq_mul, mul_one]
    · exact (prob_integrable ξ.variation hD).const_mul _
    · exact integrable_const _
  have bdd (ν) : ‖f ν‖ ≤ 1 := by
    have hi := scaled_distinct ν
    change a * eventProb D ν ≤ 1 at hi
    have lo : 0 ≤ a * eventProb D ν := mul_nonneg (by dsimp [a]; positivity) measureReal_nonneg
    rw [Real.norm_eq_abs, abs_le]
    dsimp only [f]
    constructor <;> linarith
  have bd := VectorMeasure.norm_integral_le_of_norm_le_const (μ := ξ)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip) (f := f)
    (Filter.Eventually.of_forall bdd)
  rw [eq] at bd
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using bd)

/-- **The law of a uniformly permuted list of labels.** Give each ordering of the $n$
distinct labels mass $1/n!$, with zero mass on repeated labels.

Source: Janson, Konstantopoulos and Yuan, [§3, pp. 5–6](https://arxiv.org/pdf/1410.1777v3#page=5),
for the orbit law of the list of distinct indices. -/
@[expose] public def permutationLaw (n : ℕ) : Measure (Fin n → Fin n) :=
  ((n.factorial : ℝ≥0∞)⁻¹) • ∑ e : Equiv.Perm (Fin n), Measure.dirac (e : Fin n → Fin n)

private lemma orbit_apply (B : Set (Fin n → Fin n)) : permutationLaw n B =
    ((n.factorial : ℝ≥0∞)⁻¹) *
      ∑ e : Equiv.Perm (Fin n), B.indicator (fun _ ↦ 1) (e : Fin n → Fin n) := by
  rw [permutationLaw, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_eq_mul, Measure.dirac_apply' _ (Set.Finite.measurableSet (Set.toFinite B))]
  rfl

public instance (n : ℕ) : IsProbabilityMeasure (permutationLaw n) := by
  constructor
  rw [orbit_apply]
  simp only [Set.indicator_univ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero n)
    (ENNReal.natCast_ne_top _)

/-- **Reordering a uniform permutation.** Permuting the positions in a uniform ordering of
all labels leaves its law unchanged.

Source: Janson, Konstantopoulos and Yuan, [§3, p. 5](https://arxiv.org/pdf/1410.1777v3#page=5),
for the permutation-averaged orbit law. -/
public theorem permutationLaw_invariant (e : Equiv.Perm (Fin n)) :
    (permutationLaw n).map (fun x ↦ x ∘ e) = permutationLaw n := by
  ext B hB
  rw [Measure.map_apply (measurable_of_finite _) hB, orbit_apply, orbit_apply]
  congr 1
  have eq := Equiv.sum_comp (Equiv.mulRight e)
    (fun j : Equiv.Perm (Fin n) ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (j : Fin n → Fin n))
  exact eq

/-- **Distinctness under the uniform permutation law.** Every label occurs exactly once
with probability one.

Source: Janson, Konstantopoulos and Yuan, [§3, pp. 5–6](https://arxiv.org/pdf/1410.1777v3#page=5),
for the orbit law of distinct indices. -/
public theorem permutationLaw_bijective :
    (permutationLaw n).real {g | Function.Bijective g} = 1 := by
  rw [measureReal_def, orbit_apply]
  have term (e : Equiv.Perm (Fin n)) :
      ({g : Fin n → Fin n | Function.Bijective g} : Set _).indicator (fun _ ↦ (1 : ℝ≥0∞)) e = 1 :=
    Set.indicator_of_mem e.bijective _
  simp only [term, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  field_simp

private def parity (ν : ProbabilityMeasure (Fin n)) : ℝ :=
  (-1) ^ (n - (univ.filter fun i : Fin n ↦ (ν : Measure _).real {i} ≠ 0).card)

private lemma meas_parity : Measurable (parity (n := n)) := by
  classical
  let supp (ν : ProbabilityMeasure (Fin n)) :=
    univ.filter fun i : Fin n ↦ (ν : Measure _).real {i} ≠ 0
  let card (ν : ProbabilityMeasure (Fin n)) :=
    ∑ i : Fin n, if (ν : Measure _).real {i} ≠ 0 then 1 else 0
  have e (ν : ProbabilityMeasure (Fin n)) : (supp ν).card = card ν := by
    dsimp [supp, card]
    rw [← Finset.sum_filter]
    simp
  change Measurable (fun ν : ProbabilityMeasure (Fin n) ↦ (-1 : ℝ) ^ (n - (supp ν).card))
  simp_rw [e]
  apply (measurable_of_countable (fun k : ℕ ↦ (-1 : ℝ) ^ (n - k))).comp
  apply Finset.measurable_sum
  intro i _
  apply Measurable.ite _ measurable_const measurable_const
  have mf : Measurable (fun ν : ProbabilityMeasure (Fin n) ↦ (ν : Measure _).real {i}) :=
    ((Measure.measurable_coe (measurableSet_singleton i)).comp
      measurable_subtype_coe).ennreal_toReal
  exact (mf (measurableSet_singleton 0)).compl

private lemma parity_emp [NeZero n] (t : Finset (Fin n)) (g : Fin n → Fin n)
    (hg : Function.Bijective g) :
    weight t * parity (empirical t g) = |weight t| := by
  classical
  by_cases hu : t = univ
  · simp [weight, hu, NeZero.ne n]
  let S := kept t
  have support : (univ.filter fun i : Fin n ↦ (empirical t g : Measure _).real {i} ≠ 0) =
      S.image g := by
    ext i
    obtain ⟨j, rfl⟩ := hg.2 i
    simp only [mem_filter, Finset.mem_univ, true_and, mem_image]
    have eq : g ⁻¹' {g j} = {j} := by
      ext x
      exact hg.1.eq_iff
    change ((Measure.uniformOfFinset (kept t)).map g).real {g j} ≠ 0 ↔ _
    rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _), eq,
      measureReal_def, Measure.uniformOfFinset_apply_singleton]
    by_cases h : j ∈ S
    · apply iff_of_true (by simp [← show S = kept t from rfl, h,
        show S ≠ ∅ from (kept_ne t).ne_empty])
        ⟨j, h, rfl⟩
    · apply iff_of_false _ (fun ⟨k, hk, e⟩ ↦ h (hg.1 e ▸ hk))
      simp [← show S = kept t from rfl, h]
  rw [parity, support, card_image_of_injective _ hg.1]
  simp only [S, kept, ite_eq_right hu, card_compl, Fintype.card_fin,
    Nat.sub_sub_self (show t.card ≤ n by simpa using t.card_le_univ)]
  have sq : ((-1 : ℝ) ^ t.card) * ((-1 : ℝ) ^ t.card) = 1 := by
    rw [← mul_pow]
    norm_num
  simp [weight, abs_div, abs_mul, abs_pow]
  linear_combination (tᶜ.card : ℝ) ^ n / n.factorial * sq

/-- **Sharpness for the sub-sample construction.** For a uniformly random permutation of $n$
labels the explicit directing measure has total variation exactly
$\frac1{n!}\sum_{j=0}^n {n\choose j}j^n$. Thus the uniform upper bound for this construction
cannot be reduced, although other directing measures are allowed for the same law.

Source: S. Janson, [(7.9)–(7.11)](https://arxiv.org/pdf/1811.02450#page=31), for the extremal role of the uniform permutation law. The equality above is for the particular sub-sample representation, not an assertion that its cost is minimal. -/
public theorem variation_directing_permutation (n : ℕ) [NeZero n] :
    (directing (permutationLaw n)).variation.real Set.univ =
      (∑ j ∈ range (n + 1), (n.choose j : ℝ) * (j : ℝ) ^ n) / n.factorial := by
  let μ := permutationLaw n
  let ξ := directing μ
  let : IsFiniteMeasure ξ.variation :=
    ξ.totalVariation_eq_variation ▸ inferInstanceAs (IsFiniteMeasure ξ.totalVariation)
  have bound (ν : ProbabilityMeasure (Fin n)) : ‖parity ν‖ ≤ 1 := by simp [parity, norm_pow]
  have repr := integrate_bounded μ (parity (n := n)) meas_parity bound
  have ae : ∀ᵐ g ∂μ, Function.Bijective g := by
    apply (mem_ae_iff_prob_eq_one (Set.Finite.measurableSet (Set.toFinite _))).2
    apply (ENNReal.toReal_eq_one_iff _).1
    exact permutationLaw_bijective
  have integ : (∫ᵛ ν, parity ν ∂<•ξ) = ∑ t : Finset (Fin n), |weight t| := by
    rw [repr]
    calc
      _ = ∫ _g, ∑ t : Finset (Fin n), |weight t| ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae] with g hg
        exact sum_congr rfl fun t _ ↦ parity_emp t g hg
      _ = _ := by simp
  apply le_antisymm (variation_directing_le μ)
  have bd := VectorMeasure.norm_integral_le_of_norm_le_const (μ := ξ)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip) (f := parity)
    (Filter.Eventually.of_forall bound)
  rw [integ] at bd
  have non : 0 ≤ ∑ t : Finset (Fin n), |weight t| := sum_nonneg (fun _ _ ↦ abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg non, abs_weights] at bd
  simpa [ξ] using bd

/-- **Sharp total variation for two labels drawn without replacement.** Among all signed
mixing measures for the uniform law on the two different orderings of the labels, the least
possible total variation mass is exactly three.

Sources:
- Janson, Konstantopoulos and Yuan, [Example 2(i)](https://arxiv.org/pdf/1410.1777v3#page=3), give the three-atom signed representation.
- S. Janson, [Example 5.2, (5.7)–(5.9)](https://arxiv.org/pdf/1811.02450#page=21) and [§7.2, (7.9)](https://arxiv.org/pdf/1811.02450#page=31), proves that three is the minimum for this law. -/
public theorem least_variation_two : IsLeast
    {v : ℝ | ∃ ξ : SignedMeasure (ProbabilityMeasure (Fin 2)), ξ.variation.real Set.univ = v ∧
      ∀ B : Set (Fin 2 → Fin 2), MeasurableSet B → (permutationLaw 2).real B =
        ∫ᵛ ν, (Measure.pi fun _ : Fin 2 ↦ (ν : Measure (Fin 2))).real B ∂<•ξ} 3 := by
  have low (ξ : SignedMeasure (ProbabilityMeasure (Fin 2)))
      (h : ∀ B : Set (Fin 2 → Fin 2), MeasurableSet B →
       (permutationLaw 2).real B =
        ∫ᵛ ν, (Measure.pi fun _ : Fin 2 ↦ (ν : Measure (Fin 2))).real B ∂<•ξ) :
      3 ≤ ξ.variation.real Set.univ := by
    have H := variation_ge_of_distinct (permutationLaw 2) permutationLaw_bijective ξ h
    norm_num [Nat.factorial] at H
    exact H
  have rep := fun (B : Set (Fin 2 → Fin 2)) (hB : MeasurableSet B) ↦
    signed_iid_representation (permutationLaw 2) permutationLaw_invariant hB
  constructor
  · refine ⟨directing (permutationLaw 2), le_antisymm ?_ (low _ rep), rep⟩
    have hi := variation_directing_le (permutationLaw 2)
    norm_num [sum_range_succ, Nat.choose, Nat.factorial] at hi
    exact hi
  · rintro v ⟨ξ, rfl, h⟩
    exact low _ h

end ProbabilityTheory.FiniteExchangeability
