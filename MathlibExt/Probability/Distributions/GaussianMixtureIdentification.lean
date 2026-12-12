/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

/-!
# Identifiability of finite Gaussian mixtures

For a given finite set of distinct component laws, one can choose a continuous linear
functional before choosing the weights. The projected law, not a single draw, determines
the weights. Covariances may be singular.
-/

noncomputable section
open MeasureTheory Finset Filter Polynomial
open scoped NNReal Topology ProbabilityTheory
namespace ProbabilityTheory.GaussianMixture

private def exponent (k : ℝ × ℝ) (t : ℝ) := k.2 * t + k.1 * t ^ 2 / 2

private lemma decay {u v : ℝ × ℝ} (hlt : toLex u < toLex v) :
    Tendsto (fun t ↦ Real.exp (exponent u t - exponent v t)) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  rcases Prod.Lex.toLex_lt_toLex.1 hlt with h | ⟨h, hm⟩
  · have h₁ := tendsto_atTop_add_const_right atTop (v.2 - u.2)
      (tendsto_id.const_mul_atTop (show 0 < (v.1 - u.1) / 2 by linarith))
    have h₂ := tendsto_neg_atTop_atBot.comp (h₁.atTop_mul_atTop₀ tendsto_id)
    convert h₂ using 1; ext t; simp [exponent]; ring
  · have H := tendsto_id.const_mul_atTop_of_neg (show u.2 - v.2 < 0 by linarith)
    convert H using 1; ext t; simp [exponent, h]; ring

private lemma exp_independent {ι : Type*} (s : Finset ι) (k : ι → ℝ × ℝ)
    (hk : Set.InjOn k ↑s) (c : ι → ℝ)
    (hz : ∀ t, ∑ i ∈ s, c i * Real.exp (exponent (k i) t) = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  intro i hi; by_contra hc
  let S := s.filter fun j ↦ c j ≠ 0
  obtain ⟨a, ha, hmax⟩ := S.exists_max_image (fun j ↦ toLex (k j)) ⟨i, mem_filter.2 ⟨hi, hc⟩⟩
  have ha' := mem_filter.1 ha
  let f j t := c j * Real.exp (exponent (k j) t - exponent (k a) t)
  have total (t : ℝ) : ∑ j ∈ S, f j t = 0 := by
    rw [show ∑ j ∈ S, f j t = ∑ j ∈ s, f j t from sum_filter_of_ne (by
      intro j _ hj hzero; apply hj; simp [f, hzero])]
    simp only [f, Real.exp_sub, ← mul_div_assoc, ← sum_div, hz, zero_div]
  have lim := tendsto_finsetSum (S.erase a) (f := fun j ↦ f j) (a := fun _ ↦ 0) (by
    intro j hj; obtain ⟨hne, hj⟩ := mem_erase.1 hj
    have hlt : toLex (k j) < toLex (k a) := lt_of_le_of_ne (hmax j hj) fun e ↦
      hne (hk (mem_filter.1 hj).1 ha'.1 (congrArg ofLex e))
    simpa only [mul_zero] using (decay hlt).const_mul (c j))
  have eq (t : ℝ) : (∑ j ∈ S.erase a, f j t) + c a = 0 := by
    simpa only [← sum_erase_add _ _ ha, f, sub_self, Real.exp_zero, mul_one] using total t
  have H := tendsto_nhds_unique ((lim.add_const (c a)).congr eq) tendsto_const_nhds
  exact ha'.2 (by simpa using H)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]

private def key (μ : Measure E) (L : StrongDual ℝ E) : ℝ × ℝ :=
  (covarianceBilinDual μ L L, L (∫ x, id x ∂μ))
private def score (μ : Measure E) (L : StrongDual ℝ E) := (key μ L).1 + (key μ L).2

private lemma separates {μ ν : Measure E} [IsGaussian μ] [IsGaussian ν] (hne : μ ≠ ν) :
    ∃ L, score μ L ≠ score ν L := by
  by_contra! h; apply hne
  apply Measure.ext_of_charFunDual; ext L
  have h₁ := h L; have h₂ := h (-L)
  simp only [score, key, map_neg, neg_apply, neg_neg] at h₁ h₂
  rw [IsGaussian.charFunDual_eq', IsGaussian.charFunDual_eq',
    show L (∫ x, id x ∂μ) = L (∫ x, id x ∂ν) by linarith,
    show covarianceBilinDual μ L L = covarianceBilinDual ν L L by linarith]

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma line_poly (μ : Measure E) (U V : StrongDual ℝ E) :
    ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = score μ (U + t • V) := by
  let B := covarianceBilinDual μ
  let m := ∫ x, id x ∂μ
  refine ⟨C (B U U + U m) + C (B U V + B V U + V m) * X + C (B V V) * X ^ 2, ?_⟩
  intro t; simp [score, key, B, m, map_add, map_smul]; ring

omit [CompleteSpace E] [SecondCountableTopology E] in
private lemma distinguish {ι : Type*} (s : Finset ι) (μ ν : ι → Measure E)
    (h : ∀ i ∈ s, ∃ L, score (μ i) L ≠ score (ν i) L)
    (O : Set (StrongDual ℝ E)) (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ L ∈ O, ∀ i ∈ s, score (μ i) L ≠ score (ν i) L := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨hn.choose, hn.choose_spec, by simp⟩
  | insert j s hj ih =>
    obtain ⟨U, hU, hu⟩ := ih (fun i hi ↦ h i (mem_insert_of_mem hi))
    obtain ⟨V, hv⟩ := h j (mem_insert_self ..)
    have along (i) (hi : i ∈ insert j s) : ∀ᶠ t : ℝ in cofinite,
        score (μ i) (U + t • (V - U)) ≠ score (ν i) (U + t • (V - U)) := by
      obtain ⟨p, hp⟩ := line_poly (μ i) U (V - U)
      obtain ⟨q, hq⟩ := line_poly (ν i) U (V - U)
      have hn : p - q ≠ 0 := by
        intro he; have eq (t : ℝ) := congrArg (eval t) (sub_eq_zero.1 he)
        simp only [hp, hq] at eq
        rcases mem_insert.1 hi with rfl | hi
        · exact hv (by simpa using eq 1)
        · exact hu i hi (by simpa using eq 0)
      have H := (p - q).finite_setOfPred_isRoot hn
      apply eventually_cofinite.2; convert H using 1
      ext t; simp [IsRoot, hp, hq, sub_eq_zero]
    have near : ∀ᶠ t : ℝ in 𝓝 0, U + t • (V - U) ∈ O :=
      (show Continuous (fun t : ℝ ↦ U + t • (V - U)) by fun_prop).continuousAt
        (ho.mem_nhds (by simpa using hU))
    obtain ⟨t, hO, ht⟩ := ((near.filter_mono nhdsWithin_le_nhds).and
      (((insert j s).eventually_all.2 along).filter_mono (nhdsNE_le_cofinite 0))).exists
    exact ⟨U + t • (V - U), hO, ht⟩

private lemma projected_transform {ι : Type*} (s : Finset ι) (μ : ι → Measure E)
    (hg : ∀ i ∈ s, IsGaussian (μ i)) (w : ι → ℝ≥0) (L : StrongDual ℝ E) (t : ℝ) :
    mgf id (((∑ i ∈ s, w i • μ i) : Measure E).map L) t =
      ∑ i ∈ s, (w i : ℝ) * Real.exp (exponent (key (μ i) L) t) := by
  have meas := L.continuous.measurable
  have dist (i) (hi : i ∈ s) : (μ i).map L =
      gaussianReal (key (μ i) L).2 (key (μ i) L).1.toNNReal := by
    have := hg i hi
    rw [IsGaussian.map_eq_gaussianReal, L.integral_comp_id_comm' IsGaussian.integrable_id,
      ← covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id]; rfl
  rw [Measure.map_finset_sum meas.aemeasurable]
  simp_rw [Measure.map_smul _ meas.aemeasurable]
  rw [mgf, integral_finsetSum_measure]
  · apply sum_congr rfl; intro i hi
    rw [integral_smul_nnreal_measure, dist i hi]
    change (w i : ℝ) * mgf id _ t = _
    have hpos : 0 ≤ covarianceBilinDual (μ i) L L := covarianceBilinDual_self_nonneg L
    rw [mgf_id_gaussianReal, Real.coe_toNNReal (key (μ i) L).1 hpos]; rfl
  · intro i hi; apply Integrable.smul_measure_nnreal; rw [dist i hi]
    exact integrable_exp_mul_gaussianReal _

/-- **A dense set of projections identifies all Gaussian mixture weights.**
Fix a finite set of distinct Gaussian laws on a separable real Banach space. A norm-dense
set of continuous real linear functionals has the following property: for every two choices
of finite nonnegative weights, their projected mixture laws agree exactly when the weights
agree on that set. The weights need not sum to one, and the component laws may be singular.

Sources:
- H. Holzmann, A. Munk and T. Gneiting, [*Identifiability of finite mixtures of elliptical distributions*, §2.1, Lemma 1, p. 5, proof p. 14](https://www.stochastik.math.uni-goettingen.de/preprints/identifiability_elliptical.pdf#page=14), credit Yakowitz and Spragins (1968, p. 211) for one direction separating a fixed finite list of Euclidean parameters; their elliptical densities have positive definite scatter.
- D. Xu, S. Lachapelle and S. Magliacane, [Appendix B.1, proof of Theorem B.5, (45)–(58), PDF pp. 18–20](https://arxiv.org/pdf/2604.13218v1#page=18), use polynomial separation of projected Euclidean means and covariance matrices. Norm-density in the Banach dual for one scalar observation, simultaneously for every weight vector on the fixed laws, is established here. -/
public theorem dense_identifying_projections {ι : Type*} (s : Finset ι) (μ : ι → Measure E)
    (hg : ∀ i ∈ s, IsGaussian (μ i)) (hd : Set.InjOn μ ↑s) :
    Dense {L : StrongDual ℝ E | ∀ w v : ι → ℝ≥0,
      ((∑ i ∈ s, w i • μ i) : Measure E).map L = ((∑ i ∈ s, v i • μ i) : Measure E).map L ↔
        ∀ i ∈ s, w i = v i} := by
  classical
  rw [dense_iff_inter_open]; intro O ho hn
  obtain ⟨L, hO, hL⟩ := distinguish s.offDiag (fun p ↦ μ p.1) (fun p ↦ μ p.2) (by
    intro p hp; obtain ⟨h₁, h₂, hne⟩ := mem_offDiag.1 hp
    have := hg _ h₁; have := hg _ h₂
    exact separates (fun e ↦ hne (hd h₁ h₂ e))) O ho hn
  refine ⟨L, hO, fun w v ↦ ⟨fun eq ↦ ?_, fun eq ↦ ?_⟩⟩
  · have hk : Set.InjOn (fun i ↦ key (μ i) L) ↑s := by
      intro i hi j hj e; by_contra hne
      exact hL (i, j) (mem_offDiag.2 ⟨hi, hj, hne⟩) (congrArg (fun k : ℝ × ℝ ↦ k.1 + k.2) e)
    have hz (t : ℝ) := congrArg (fun m : Measure ℝ ↦ mgf id m t) eq
    simp only [projected_transform s μ hg] at hz
    have H := exp_independent s _ hk (fun i ↦ (w i : ℝ) - v i) (fun t ↦ by
      simp only [sub_mul, sum_sub_distrib, hz t, sub_self])
    intro i hi; exact_mod_cast sub_eq_zero.1 (H i hi)
  · congr 1; exact sum_congr rfl fun i hi ↦ by rw [eq i hi]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E] in
private lemma collect {ι : Type*} (s : Finset ι) (μ : ι → Measure E) (w : ι → ℝ≥0)
    (D : Finset (Measure E)) (hD : ∀ i ∈ s, μ i ∈ D) [DecidableEq (Measure E)] :
    ∑ i ∈ s, w i • μ i = ∑ ρ ∈ D, (∑ i ∈ s with μ i = ρ, w i) • ρ := by
  rw [← sum_fiberwise_of_maps_to (f := fun i ↦ w i • μ i) hD]
  apply sum_congr rfl; intro ρ _; rw [Finset.sum_smul]
  apply sum_congr rfl; intro i hi; rw [(mem_filter.1 hi).2]

open scoped Classical in
/-- **Finite Gaussian mixtures identify the total weight of each component law.**
Two finite nonnegatively weighted sums of Gaussian measures on a separable real Banach space
are equal if and only if the total weight assigned to each law agrees. The two index sets
may differ. Repeated laws, zero weights and point masses are permitted.

Sources:
- H. Teicher, [*Identifiability of Finite Mixtures*, abstract, p. 1265](https://doi.org/10.1214/aoms/1177703862), for finite univariate normal mixtures.
- H. Holzmann, A. Munk and T. Gneiting, [§1, p. 2, and §2, (2), p. 4](https://www.stochastik.math.uni-goettingen.de/preprints/identifiability_elliptical.pdf#page=4), credit Yakowitz and Spragins for multivariate normal mixtures. The Banach-space statement here collects repeated components and allows arbitrary finite nonnegative total mass. -/
public theorem sum_gaussian_eq_iff {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (μ : ι → Measure E) (ν : κ → Measure E) (hμ : ∀ i ∈ s, IsGaussian (μ i))
    (hν : ∀ j ∈ t, IsGaussian (ν j)) (w : ι → ℝ≥0) (v : κ → ℝ≥0) :
    ∑ i ∈ s, w i • μ i = ∑ j ∈ t, v j • ν j ↔ ∀ ρ : Measure E,
      (∑ i ∈ s with μ i = ρ, w i) = ∑ j ∈ t with ν j = ρ, v j := by
  classical
  let D := s.image μ ∪ t.image ν
  have h₁ (i) (hi : i ∈ s) : μ i ∈ D := mem_union_left _ (mem_image_of_mem _ hi)
  have h₂ (j) (hj : j ∈ t) : ν j ∈ D := mem_union_right _ (mem_image_of_mem _ hj)
  rw [collect s μ w D h₁, collect t ν v D h₂]
  constructor
  · intro eq
    obtain ⟨L, hL⟩ := (dense_identifying_projections D id (by
      intro ρ hρ; rcases mem_union.1 hρ with hl | hr
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hl; exact hμ i hi
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hr; exact hν j hj) Function.injective_id.injOn).nonempty
    intro ρ; by_cases hρ : ρ ∈ D
    · exact (hL _ _).1 (congrArg (Measure.map L) eq) ρ hρ
    · have f₁ : (s.filter fun i ↦ μ i = ρ) = ∅ := by
        apply filter_eq_empty_iff.2; intro i hi he; exact hρ (he ▸ h₁ i hi)
      have f₂ : (t.filter fun j ↦ ν j = ρ) = ∅ := by
        apply filter_eq_empty_iff.2; intro j hj he; exact hρ (he ▸ h₂ j hj)
      simp [f₁, f₂]
  · intro eq; exact sum_congr rfl fun ρ _ ↦ by rw [eq ρ]

/-- **Unique relabeling of positive Gaussian mixtures.**
For two finite presentations by Gaussian laws on a separable real Banach space, suppose the
laws within each presentation are distinct and every weight is positive. The mixture measures
are equal if and only if there is a unique bijection of the index types preserving laws and
weights. No nonsingularity or normalization of the weights is required.

Source: D. Xu, S. Lachapelle and S. Magliacane, [Appendix B, Definition B.1 and Theorem B.2, PDF pp. 13–14](https://arxiv.org/pdf/2604.13218v1#page=13), state Euclidean identification up to permutation for potentially singular Gaussian mixtures and attribute it to Yakowitz and Spragins (1968, Proposition 2). Here relabeling is formulated for unnormalized finite sums on a Banach space. -/
public theorem sum_eq_iff_unique_relabel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : ι → Measure E) (ν : κ → Measure E) [∀ i, IsGaussian (μ i)] [∀ j, IsGaussian (ν j)]
    (hμ : Function.Injective μ) (hν : Function.Injective ν) (w : ι → ℝ≥0) (v : κ → ℝ≥0)
    (hw : ∀ i, 0 < w i) (hv : ∀ j, 0 < v j) :
    ∑ i, w i • μ i = ∑ j, v j • ν j ↔ ∃! e : ι ≃ κ, ∀ i, μ i = ν (e i) ∧ w i = v (e i) := by
  classical
  constructor
  · intro h
    have H := (sum_gaussian_eq_iff univ univ μ ν (fun _ _ ↦ inferInstance)
      (fun _ _ ↦ inferInstance) w v).1 h
    have left (i) := H (μ i)
    have right (j) := H (ν j)
    simp only [sum_filter, hμ.eq_iff, sum_ite_eq', mem_univ, ite_true] at left
    simp only [sum_filter, hν.eq_iff, sum_ite_eq', mem_univ, ite_true] at right
    have hits (i) : ∃ j, ν j = μ i := by
      by_contra! hn; apply (hw i).ne'; simpa [hn] using left i
    choose f hf using hits
    have onto (j) : ∃ i, μ i = ν j := by
      by_contra! hn; apply (hv j).ne'; simpa [hn] using (right j).symm
    let e := Equiv.ofBijective f
      ⟨fun i k he ↦ hμ ((hf i).symm.trans ((congrArg ν he).trans (hf k))),
      fun j ↦ by obtain ⟨i, hi⟩ := onto j; exact ⟨i, hν ((hf i).trans hi)⟩⟩
    have ok (i) : μ i = ν (e i) ∧ w i = v (e i) := by
      refine ⟨(hf i).symm, ?_⟩; have eq := left i
      rw [← hf i] at eq; change w i = v (f i); simpa [hν.eq_iff] using eq
    refine ⟨e, ok, fun g hg ↦ Equiv.ext fun i ↦ hν (((hg i).1).symm.trans (ok i).1)⟩
  · rintro ⟨e, he, _⟩; rw [← e.sum_comp (fun j ↦ v j • ν j)]
    apply sum_congr rfl; intro i _; rw [(he i).1, (he i).2]

/-- **Distinct Gaussian laws are linearly independent as signed measures.**
For an injective family of Gaussian laws on a separable real Banach space, a finite real
linear combination of the corresponding signed measures vanishes only when every coefficient
in the combination vanishes. The family may include point masses.

Source: H. Holzmann, A. Munk and T. Gneiting, [§2, immediately following (2), p. 4](https://www.stochastik.math.uni-goettingen.de/preprints/identifiability_elliptical.pdf#page=4), credit Yakowitz and Spragins for equivalence of finite-mixture identifiability and real linear independence. The signed-measure conclusion here is over the stated Banach space. -/
public theorem linearIndependent_toSignedMeasure {ι : Type*} (μ : ι → Measure E)
    [∀ i, IsGaussian (μ i)] (hd : Function.Injective μ) :
    LinearIndependent ℝ (fun i ↦ (μ i).toSignedMeasure) := by
  classical
  rw [linearIndependent_iff']; intro s c hz
  let pos i := (c i).toNNReal
  let neg i := (-c i).toNNReal
  have split (i) : (pos i : ℝ) - neg i = c i :=
    posPart_sub_negPart (c i)
  have pos_eq : (∑ i ∈ s, pos i • (μ i).toSignedMeasure) =
      ∑ i ∈ s, neg i • (μ i).toSignedMeasure := by
    apply sub_eq_zero.1; rw [← sum_sub_distrib, ← hz]; apply sum_congr rfl; intro i _
    change (pos i : ℝ) • (μ i).toSignedMeasure - (neg i : ℝ) • (μ i).toSignedMeasure = _
    exact (sub_smul (pos i : ℝ) (neg i : ℝ) (μ i).toSignedMeasure).symm.trans
      (congrArg (· • (μ i).toSignedMeasure) (split i))
  have push (w : ι → ℝ≥0) (t : Finset ι) : (∑ i ∈ t, w i • μ i).toSignedMeasure =
      ∑ i ∈ t, w i • (μ i).toSignedMeasure := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih => simp [sum_insert hi, ih]
  have eq := Measure.toSignedMeasure_eq_toSignedMeasure_iff.1
    ((push pos s).trans (pos_eq.trans (push neg s).symm))
  have totals := (sum_gaussian_eq_iff s s μ μ (fun _ _ ↦ inferInstance)
    (fun _ _ ↦ inferInstance) pos neg).mp eq
  intro i hi
  have equal := totals (μ i)
  simp only [sum_filter, hd.eq_iff, sum_ite_eq', hi, ite_true] at equal
  rw [← split i, equal, sub_self]

end ProbabilityTheory.GaussianMixture
