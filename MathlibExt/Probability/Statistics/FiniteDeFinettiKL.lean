/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Constructions.Pi
import MathlibExt.Probability.Sampling.WithoutReplacement
import Mathlib.Probability.HasLaw
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-!
# Sharp finite de Finetti approximation in relative entropy

Take conditionally independent draws from the empirical law of an exchangeable finite sample.
The probability of avoiding repeated indices gives a universal log-loss bound. Distinct labels
witness its optimality even when the competing iid mixture is allowed an arbitrary mixing law.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set Finset Filter
open scoped ENNReal NNReal ProbabilityTheory
namespace ProbabilityTheory.FiniteDeFinetti

private abbrev maps (n k : ℕ) := Fin k → Fin n
private abbrev U (α : Type*) [MeasurableSpace α] := uniformOn (Set.univ : Set α)
private abbrev good (n k : ℕ) : Set (maps n k) := {e | Function.Injective e}

private lemma chance (n k : ℕ) : U (maps n k) (good n k) =
    (n.descFactorial k : ℝ≥0∞) / (n : ℝ≥0∞) ^ k := by
  classical
  rw [uniformOn_univ, Measure.count_apply_finite _ (good n k).toFinite]
  have eq : (good n k).toFinite.toFinset.card = n.descFactorial k := by
    have H := Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin n))
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin] at H
    rw [Set.Finite.card_toFinset]; exact H
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, eq]

private lemma cond_kl {α : Type*} [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q]
    {A : Set α} (ha : MeasurableSet A) (hp : Q A ≠ 0) :
    klDiv (cond Q A) Q = ENNReal.ofReal (-Real.log (Q.real A)) := by
  let R := cond Q A
  have : IsProbabilityMeasure R := cond_isProbabilityMeasure hp
  have ac : R ≪ Q := cond_absolutelyContinuous
  have rn := Measure.rnDeriv_smul_left_of_ne_top (Q.restrict A) Q (r := (Q A)⁻¹) (by simpa)
  have ll : llr R Q =ᵐ[R] fun _ ↦ -Real.log (Q.real A) := by
    filter_upwards [rn.filter_mono ac.ae_le,
      (Measure.rnDeriv_restrict_self Q ha).filter_mono ac.ae_le,
      ae_cond_mem (μ := Q) ha] with x h₁ h₂ hx
    change Real.log (((Q A)⁻¹ • Q.restrict A).rnDeriv Q x).toReal = _
    rw [h₁, Pi.smul_apply, h₂, indicator_of_mem hx, Pi.one_apply, smul_eq_mul, mul_one,
      ENNReal.toReal_inv, Real.log_inv]; rfl
  change klDiv R Q = _
  rw [klDiv_of_ac_of_integrable ac ((integrable_congr ll).2 (integrable_const _)),
    integral_congr_ae ll, integral_const, probReal_univ, probReal_univ]; simp

variable {α : Type*} [MeasurableSpace α] {n k : ℕ}
private abbrev pick (e : maps n k) (x : Fin n → α) := fun i ↦ x (e i)
private lemma mpick (e : maps n k) : Measurable (pick (α := α) e) :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_apply (e i)
private lemma mpair : Measurable (fun p : (Fin n → α) × maps n k ↦ pick p.2 p.1) :=
  measurable_from_prod_countable_left fun _ ↦ mpick _

private def drawKernel (P : Measure (Fin n → α)) : Kernel (maps n k) (Fin k → α) :=
  ⟨fun e ↦ P.map (pick e), measurable_of_countable _⟩
private instance (P : Measure (Fin n → α)) [IsProbabilityMeasure P] :
    IsMarkovKernel (drawKernel (k := k) P) :=
  ⟨fun e ↦ by change IsProbabilityMeasure (P.map (pick e)); infer_instance⟩

/-- **Empirical iid mixture of a finite population.** Sample a population $x$ with law $P$.
Given $x$, draw $k$ times independently from its empirical distribution, the pushforward of
the uniform index by $i\mapsto x_i$. Integrating this product law over $P$ gives a measure on
ordered $k$-tuples. Positive population size is assumed in the theorems.

Source: L. Gavalakis, O. Johnson and I. Kontoyiannis, *Finite de Finetti bounds in relative
entropy*, [§3, (6)–(7), p. 5 and §7, Remark 1, p. 10](https://arxiv.org/pdf/2407.12921v1#page=5),
identify the mixing distribution as the law of the empirical measure. -/
@[expose] public def empiricalIID (P : Measure (Fin n → α)) (k : ℕ) : Measure (Fin k → α) :=
  P.bind fun x ↦ Measure.pi (fun _ : Fin k ↦ (uniformOn (Set.univ : Set (Fin n))).map x)

private lemma uniform_pi : (Measure.pi (fun _ : Fin k ↦ U (Fin n))) = U (maps n k) := by
  apply Measure.ext_of_singleton; intro e; rw [Measure.pi_singleton]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, Fintype.card_fun,
    Nat.cast_pow, Finset.prod_const, Finset.card_univ, one_div, ENNReal.inv_pow]

private lemma draw_eq (P : Measure (Fin n → α)) [IsProbabilityMeasure P] :
    (U (maps n k)).bind (drawKernel P) = empiricalIID P k := by
  let V := U (maps n k)
  let H (x : Fin n → α) := Measure.pi (fun _ : Fin k ↦ (U (Fin n)).map x)
  have pi (x : Fin n → α) : H x = V.map (fun e ↦ pick e x) := by
    rw [show V = Measure.pi (fun _ : Fin k ↦ U (Fin n)) from uniform_pi.symm]
    exact (Measure.pi_map_pi (f := fun _ : Fin k ↦ x)
      (fun _ ↦ (measurable_of_countable _).aemeasurable)).symm
  have mH : Measurable H := Measure.measurable_measure.2 fun B hB ↦ by
    simp_rw [pi, Measure.map_apply (measurable_of_countable _) hB]
    exact measurable_measure_prodMk_left (ν := V) (mpair hB)
  ext B hB; rw [Measure.bind_apply hB (drawKernel P).measurable.aemeasurable, empiricalIID,
    Measure.bind_apply hB mH.aemeasurable]
  change (∫⁻ e, (P.map (pick e)) B ∂V) = ∫⁻ x, H x B ∂P
  simp_rw [Measure.map_apply (mpick _) hB, pi, Measure.map_apply (measurable_of_countable _) hB]
  exact (Measure.prod_apply_symm (μ := P) (ν := V) (mpair hB)).symm.trans
    (Measure.prod_apply (mpair hB))

public instance [NeZero n] (P : Measure (Fin n → α)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (empiricalIID P k) := by
  rw [← draw_eq]; infer_instance

private lemma equal_pick (P : Measure (Fin n → α))
    (h : ∀ σ : Equiv.Perm (Fin n), P.map (fun x i ↦ x (σ i)) = P) (e j : Fin k ↪ Fin n) :
    P.map (pick e) = P.map (pick j) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e j e.injective j.injective
  calc P.map (pick e) = (P.map (pick σ)).map (pick e) := by rw [h]
       _ = P.map (pick j) := by
         rw [Measure.map_map (mpick _) (mpick _)]; congr 1; funext x i; exact congrArg x (hσ i)

/-- **Finite de Finetti bound in relative entropy.** On any measurable alphabet, let $P$ be
an exchangeable law of $n>0$ observations. The marginal along any $k$ distinct coordinates
has KL divergence from its empirical iid mixture at most $\log(n^k/(n)_k)$, where
$(n)_k=n(n-1)\cdots(n-k+1)$. No finite-alphabet or standard-Borel assumption is needed.

Sources:
- Gavalakis, Johnson and Kontoyiannis, *Finite de Finetti bounds in relative entropy*,
  [§7, Theorem 7.2 and Remark 1, p. 10](https://arxiv.org/pdf/2407.12921v1#page=10), give the bound
  for a positive-length prefix on an arbitrary measurable space, with the empirical mixing law.
  Exchangeability gives the same marginal at any ordered set of distinct coordinates; the empty
  marginal has zero divergence.
- Song, Attiah and Yu, *Coded Downlink Massive Random Access and a Finite de Finetti Theorem*,
  [§III.B, Theorem 5, (75), p. 12](https://arxiv.org/pdf/2405.08301v3#page=12), give the discrete
  bound, including the full sample. Their divergence is in bits; natural logarithms give nats.
- Gavalakis and Kontoyiannis, [*An Information-Theoretic Proof of a Finite de Finetti Theorem*,
  p. 2, (1)](https://arxiv.org/pdf/2104.03882v2#page=2), give an earlier, weaker binary bound.
- As recorded by Gavalakis, Johnson and Kontoyiannis, [§5, Theorem 5.1, p. 8](https://arxiv.org/pdf/2407.12921v1#page=8),
  Stam (1978) bounds the relative entropy between sampling without and with replacement in terms
  of the number of colours in the urn. -/
public theorem klDiv_empiricalIID_le [NeZero n] (P : Measure (Fin n → α)) [IsProbabilityMeasure P]
    (h : ∀ σ : Equiv.Perm (Fin n), P.map (fun x i ↦ x (σ i)) = P) (e : Fin k ↪ Fin n) :
    klDiv (P.map (fun x i ↦ x (e i))) (empiricalIID P k) ≤
      ENNReal.ofReal (Real.log ((n : ℝ) ^ k / n.descFactorial k)) := by
  classical
  let V := U (maps n k)
  let A := good n k
  have hk := Fintype.card_le_of_embedding e
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  have hd := Nat.descFactorial_pos.2 (show k ≤ n by simpa using hk)
  have hp : V A ≠ 0 := by
    rw [chance]; exact ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.2 hd.ne', by finiteness⟩
  let R := cond V A
  have : IsProbabilityMeasure R := cond_isProbabilityMeasure hp
  have rep : R.bind (drawKernel P) = P.map (pick e) := by
    have H : (drawKernel P : maps n k → Measure (Fin k → α)) =ᵐ[R] fun _ ↦ P.map (pick e) := by
      filter_upwards [ae_cond_mem (μ := V) (A.to_countable.measurableSet)] with j hj
      exact equal_pick P h (⟨j, hj⟩ : Fin k ↪ Fin n) e
    rw [Measure.bind_congr_right H, Measure.bind_const, measure_univ, one_smul]
  have kl := klDiv_comp_right_le R V (drawKernel P)
  rw [rep, draw_eq, cond_kl V A.to_countable.measurableSet hp] at kl
  simpa only [measureReal_def, V, A, chance, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ← Real.log_inv, inv_div] using kl

-- Every k-subset of the labels is the range of exactly k! ordered embeddings.
private lemma ordered_sum (p : Fin n → ℝ) :
    (∑ e : Fin k ↪ Fin n, ∏ i, p (e i)) = k.factorial *
      ∑ t ∈ (univ : Finset (Fin n)).powersetCard k, ∏ j ∈ t, p j := by
  classical
  let im (e : Fin k ↪ Fin n) := univ.map e
  let T := (univ : Finset (Fin n)).powersetCard k
  have H (e : Fin k ↪ Fin n) (_ : e ∈ (Finset.univ : Finset (Fin k ↪ Fin n))) : im e ∈ T :=
    mem_powersetCard.2 ⟨subset_univ _, by simp [im]⟩
  rw [← sum_fiberwise_of_maps_to (s := Finset.univ) (t := T) (g := im) H
    (fun e ↦ ∏ i, p (e i)), mul_sum]
  apply sum_congr rfl; intro t ht
  have hc := (mem_powersetCard.1 ht).2
  let S := univ.filter fun e : Fin k ↪ Fin n ↦ im e = t
  have size : S.card = k.factorial := by
    let lift (v : Fin k ≃ t) := v.toEmbedding.trans (Function.Embedding.subtype (· ∈ t))
    have hcard : (univ : Finset (Fin k ≃ t)).card = S.card := by
      apply card_bij (fun v _ ↦ lift v)
      · intro v _; apply mem_filter.2; refine ⟨mem_univ _, ?_⟩; ext j
        simp only [im, Finset.mem_map, Finset.mem_univ, true_and]; constructor
        · rintro ⟨i, rfl⟩; exact (v i).2
        · intro hj; exact ⟨v.symm ⟨j, hj⟩, by simp [lift]⟩
      · intro v _ w _ eq; apply Equiv.ext; intro i; apply Subtype.ext
        exact congrArg (fun e : Fin k ↪ Fin n ↦ e i) eq
      · intro e he; have he' := (mem_filter.1 he).2
        let f (i : Fin k) : t := ⟨e i, he' ▸ mem_map.2 ⟨i, mem_univ _, rfl⟩⟩
        have hf : Function.Injective f := fun i j eq ↦ e.injective (congrArg Subtype.val eq)
        let v := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
          ⟨hf, by simp [hc]⟩)
        exact ⟨v, mem_univ _, by ext i; rfl⟩
    rw [← hcard, card_univ, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hc])),
      Fintype.card_fin]
  calc (∑ e ∈ S, ∏ i, p (e i)) = ∑ _e ∈ S, ∏ j ∈ t, p j := by
         apply sum_congr rfl; intro e he; rw [← (mem_filter.1 he).2]; exact (prod_map ..).symm
       _ = _ := by rw [sum_const, nsmul_eq_mul, size]

private lemma iid_good (μ : Measure (Fin n)) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : Fin k ↦ μ)) (good n k) ≤ (U (maps n k)) (good n k) := by
  classical
  let f (i : Fin n) := μ.real {i}
  let Q := Measure.pi (fun _ : Fin k ↦ μ)
  have p : ∑ i, f i = 1 := by simp [f, sum_measureReal_singleton]
  have m := Finset.sum_prod_powersetCard_le_of_sum_one univ f (fun _ _ ↦ measureReal_nonneg) p k
  have eval : Q.real (good n k) = ∑ e : Fin k ↪ Fin n, ∏ i, f (e i) := by
    let s := (good n k).toFinite.toFinset
    rw [show good n k = (s : Set (maps n k)) from (good n k).toFinite.coe_toFinset.symm,
      ← sum_measureReal_singleton, sum_subtype s (p := fun j ↦ j ∈ good n k) (by simp [s])]
    apply Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin n)); intro e
    simp only [Q, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; rfl
  change Q _ ≤ _; apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1
  change Q.real _ ≤ _; rw [eval, ordered_sum, chance, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.descFactorial_eq_factorial_mul_choose]
  simp only [card_univ, Fintype.card_fin] at m; push_cast
  exact (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ (k.factorial : ℝ))).trans_eq (by ring)

private lemma mix_meas {Θ : Type*} [MeasurableSpace Θ] (K : Kernel Θ (Fin n)) [IsMarkovKernel K] :
    Measurable (fun θ ↦ Measure.pi (fun _ : Fin k ↦ K θ)) := by
  classical
  apply Measure.measurable_measure.2; intro B _
  have H (θ) : (Measure.pi (fun _ : Fin k ↦ K θ)) B =
      ∑ x ∈ B.toFinite.toFinset, ∏ i, K θ {x i} := by
    rw [← B.toFinite.coe_toFinset, ← sum_measure_singleton]; simp [Measure.pi_singleton]
  simp_rw [H]; exact Finset.measurable_fun_sum _ (fun x _ ↦ Finset.measurable_fun_prod _
    (fun i _ ↦ K.measurable_coe (measurableSet_singleton (x i))))

private lemma kl_event {β : Type*} [MeasurableSpace β] (P Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set β} (ha : MeasurableSet A)
    (hp : P A = 1) (hq : Q A ≠ 0) : ENNReal.ofReal (-Real.log (Q.real A)) ≤ klDiv P Q := by
  classical
  let f (x : β) : Bool := decide (x ∈ A)
  have pre : f ⁻¹' {true} = A := by ext; simp [f]
  have m : Measurable f := by apply measurable_to_bool; rwa [pre]
  let ν := Q.map f
  have q : ν {true} = Q A := by rw [Measure.map_apply m (measurableSet_singleton _), pre]
  have ac : ∀ᵐ x ∂P, f x = true := (ae_iff_prob_eq_one (by fun_prop)).2 (by simpa [f] using hp)
  have A' : P.map f = Measure.dirac true := (hasLaw_dirac_of_ae_eq ac).map_eq
  have B' : cond ν {true} = Measure.dirac true := by
    have : IsProbabilityMeasure (cond ν {true}) := cond_isProbabilityMeasure (q ▸ hq)
    have ae : ∀ᵐ x ∂cond ν {true}, id x = true := ae_cond_mem (measurableSet_singleton _)
    simpa using (hasLaw_dirac_of_ae_eq ae).map_eq
  have kl := klDiv_map_le P Q m
  change klDiv (P.map f) ν ≤ _ at kl
  rw [A', ← B', cond_kl ν (measurableSet_singleton _) (q ▸ hq), measureReal_def, q] at kl
  exact kl

/-- **No iid mixture can improve the distinct-label KL bound.** If a law $P$ on $k$ draws
from $n$ labels assigns probability one to seeing distinct labels, its KL divergence from
*any* mixture of iid label laws is at least $\log(n^k/(n)_k)$ for $k\le n$. The mixing
space is arbitrary, and the component laws may assign zero probability to some labels.

Sources:
- Song, Attiah and Yu, [§III.B, Theorem 6, (79), p. 12](https://arxiv.org/pdf/2405.08301v3#page=12),
  give the lower bound for uniform sampling without replacement for $d\ge k$, including $d=k$.
  They use bits rather than nats. Their [Appendix G, (166)–(169), p. 17](https://arxiv.org/pdf/2405.08301v3#page=17)
  uses the fact that uniform label weights maximize the probability of no collisions.
- Gavalakis, Johnson and Kontoyiannis, [§4, p. 7](https://arxiv.org/pdf/2407.12921v1#page=7),
  trace the collision comparison to Freedman (1977) and the extremal total-variation result to
  Diaconis and Freedman (1980), Proposition 31. The lower bound for nonuniform laws supported on
  distinct tuples follows here by applying KL data processing to the event of no collisions. -/
public theorem le_klDiv_iidMixture_of_injective (P : Measure (Fin k → Fin n))
    [IsProbabilityMeasure P] (hp : P {x | Function.Injective x} = 1)
    {Θ : Type*} [MeasurableSpace Θ] (π : Measure Θ) [IsProbabilityMeasure π]
    (K : Kernel Θ (Fin n)) [IsMarkovKernel K] :
    ENNReal.ofReal (Real.log ((n : ℝ) ^ k / n.descFactorial k)) ≤
      klDiv P (π.bind fun θ ↦ Measure.pi (fun _ : Fin k ↦ K θ)) := by
  classical
  let A := good n k; let V := U (maps n k)
  let f (θ) := Measure.pi (fun _ : Fin k ↦ K θ)
  let Q := π.bind f
  have mf : Measurable f := mix_meas K
  have : IsProbabilityMeasure Q := ⟨by simp [Q, Measure.bind_apply .univ mf.aemeasurable, f]⟩
  have hA := A.to_countable.measurableSet
  have le : Q A ≤ V A := by
    rw [Measure.bind_apply hA mf.aemeasurable]
    exact (lintegral_mono (fun θ ↦ iid_good (K θ))).trans_eq (by simp [V, A])
  by_cases hq : Q A = 0
  · have hna : ¬ P ≪ Q := fun ac ↦ one_ne_zero (hp.symm.trans (ac hq))
    change _ ≤ klDiv P Q; rw [klDiv_of_not_ac hna]; exact le_top
  have pos : 0 < Q.real A := ENNReal.toReal_pos hq (measure_ne_top _ _)
  have le' := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 le
  have bound := (kl_event P Q hA hp hq)
  apply le_trans _ bound; apply ENNReal.ofReal_le_ofReal
  have e : Real.log ((n : ℝ) ^ k / n.descFactorial k) = -Real.log ((V A).toReal) := by
    rw [← Real.log_inv, chance, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, inv_div]
  rw [e]; exact neg_le_neg (Real.log_le_log pos le')

private lemma uniform_map_equiv {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    [Finite β] (e : Equiv.Perm β) : (U β).map e = U β := by
  let := Fintype.ofFinite β
  apply Measure.ext_of_singleton; intro x
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have pre : e ⁻¹' {x} = {e.symm x} := by ext; exact e.eq_symm_apply.symm
  rw [pre, uniformOn_univ, uniformOn_univ, Measure.count_singleton, Measure.count_singleton]

/-- **Sharpness at a uniformly shuffled population of distinct labels.** Condition a uniform
$n$-tuple of labels on injectivity, giving the uniform random permutation. Its empirical iid
mixture is uniform independent sampling, and its $k$-coordinate KL loss is exactly
$\log(n^k/(n)_k)$. The preceding lower bound applies to every competing iid mixture.

Sources:
- Song, Attiah and Yu, [§III.B, Theorems 5–6, (75), (79), p. 12](https://arxiv.org/pdf/2405.08301v3#page=12),
  identify the optimal divergence among all iid mixtures for this urn, including $k=n$.
  Changing the logarithm from base two to base $e$ expresses the result in nats.
- Johnson, Gavalakis and Kontoyiannis, *Relative entropy bounds for sampling with and without
  replacement*, [(29), p. 10](https://arxiv.org/pdf/2404.06632v1#page=10), give the divergence
  against sampling with replacement; when each label occurs once all the correction terms vanish.
- Gavalakis, Johnson and Kontoyiannis, [§§6–7, pp. 9–10](https://arxiv.org/pdf/2407.12921v1#page=9),
  connect the shuffle example to the empirical mixture bound. For the empty tuple both laws are
  point masses and the divergence is zero. -/
public theorem permutation_empiricalIID_exact [NeZero n] (e : Fin k ↪ Fin n) :
    let P := cond (uniformOn (Set.univ : Set (Fin n → Fin n))) {x | Function.Injective x}
    empiricalIID P k = uniformOn Set.univ ∧
      klDiv (P.map (fun x i ↦ x (e i))) (empiricalIID P k) =
        ENNReal.ofReal (Real.log ((n : ℝ) ^ k / n.descFactorial k)) := by
  classical
  intro P; let V := U (maps n n); let A := good n n
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne _)
  have hp : V A ≠ 0 := by
    rw [chance, Nat.descFactorial_self]
    exact ENNReal.div_ne_zero.2 ⟨Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _), by finiteness⟩
  have : IsProbabilityMeasure P := cond_isProbabilityMeasure hp
  have hA := A.to_countable.measurableSet
  have ae : ∀ᵐ x ∂P, Function.Injective x := ae_cond_mem (μ := V) hA
  have symm (σ : Equiv.Perm (Fin n)) : P.map (fun x i ↦ x (σ i)) = P := by
    let v : Equiv.Perm (maps n n) := σ.symm.arrowCongr (Equiv.refl _)
    change P.map v = P
    have hm := measurable_of_countable v
    have pre : v ⁻¹' A = A := by ext x; exact σ.injective_comp x
    ext B hB; rw [Measure.map_apply hm hB]; change cond V A (v ⁻¹' B) = cond V A B
    have eqs : v ⁻¹' (A ∩ B) = A ∩ v ⁻¹' B := by rw [Set.preimage_inter, pre]
    rw [cond_apply hA, cond_apply hA, ← eqs, ← Measure.map_apply hm (hA.inter hB),
      show V.map v = V from uniform_map_equiv v]
  let R := P.map (pick e)
  have hit : R (good n k) = 1 := by
    rw [Measure.map_apply (mpick _) (good n k).to_countable.measurableSet]
    exact (ae_iff_prob_eq_one (p := fun x : maps n n ↦ Function.Injective (pick e x))
      (measurable_of_countable _)).1 (ae.mono fun _ hx ↦ hx.comp e.injective)
  have mix : empiricalIID P k = U (maps n k) := by
    unfold empiricalIID
    have eq : (fun x : maps n n ↦ Measure.pi (fun _ : Fin k ↦ (U (Fin n)).map x)) =ᵐ[P]
        (fun _ ↦ U (maps n k)) := by
      filter_upwards [ae] with x hx
      let v : Equiv.Perm (Fin n) := Function.Embedding.equivOfFiniteSelfEmbedding ⟨x, hx⟩
      have ev : (U (Fin n)).map x = U (Fin n) := uniform_map_equiv v
      simp only [ev, uniform_pi]
    rw [Measure.bind_congr_right eq, Measure.bind_const, measure_univ, one_smul]
  refine ⟨mix, le_antisymm (klDiv_empiricalIID_le P symm e) ?_⟩
  let K := Kernel.const Unit (U (Fin n))
  have lower := le_klDiv_iidMixture_of_injective R hit (Measure.dirac ()) K
  have eq : (Measure.dirac ()).bind (fun θ ↦ Measure.pi (fun _ : Fin k ↦ K θ)) = U (maps n k) := by
    change (Measure.dirac ()).bind (fun _ ↦ Measure.pi (fun _ : Fin k ↦ U (Fin n))) = _
    rw [Measure.bind_const, measure_univ, one_smul, uniform_pi]
  rwa [mix, ← eq]

end ProbabilityTheory.FiniteDeFinetti
