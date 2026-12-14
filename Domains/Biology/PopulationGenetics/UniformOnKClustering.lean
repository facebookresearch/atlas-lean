/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Partition.Finpartition
public import MathlibExt.Probability.Distributions.Dirichlet

import Mathlib.Probability.Independence.Integration
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Uniform-on-K Dirichlet clustering

Definitions for aligned sequences:

* `WantedExt.Biology.UniformOnKClusteringWanted.Partition`,
  `WantedExt.Biology.UniformOnKClusteringWanted.Alignment`, and
  `WantedExt.Biology.UniformOnKClusteringWanted.partitionsWith` describe sequences and partitions.
* `WantedExt.Biology.UniformOnKClusteringWanted.variantCount` and
  `WantedExt.Biology.UniformOnKClusteringWanted.siteCount` count observed variants.
* `WantedExt.Biology.UniformOnKClusteringWanted.partitionPrior`,
  `WantedExt.Biology.UniformOnKClusteringWanted.Frequencies`, and
  `WantedExt.Biology.UniformOnKClusteringWanted.frequencyPrior` define the priors.
* `WantedExt.Biology.UniformOnKClusteringWanted.sequenceLikelihood`,
  `WantedExt.Biology.UniformOnKClusteringWanted.marginalLikelihood`, and
  `WantedExt.Biology.UniformOnKClusteringWanted.gammaLikelihood` define the likelihoods.
* `WantedExt.Biology.UniformOnKClusteringWanted.posteriorWeight`,
  `WantedExt.Biology.UniformOnKClusteringWanted.evidence`, and
  `WantedExt.Biology.UniformOnKClusteringWanted.posterior` define posterior probabilities.
* `WantedExt.Biology.UniformOnKClusteringWanted.polymorphicSites` records polymorphic sites.

## Main results

* `WantedExt.Biology.UniformOnKClusteringWanted.uniformOnK_dirichlet_clustering`
  states the clustering model under `1 ≤ K ≤ n` and strictly positive Dirichlet parameters.

## References

L. Cheng, T. R. Connor, J. Sirén, D. M. Aanensen, and J. Corander,
"Hierarchical and spatially explicit clustering of DNA sequences with BAPS software",
Molecular Biology and Evolution (2013), Materials and Methods and Results,
https://doi.org/10.1093/molbev/mst028.
-/

@[expose] public section

namespace WantedExt.Biology.UniformOnKClusteringWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Unlabeled partitions of the sequence indices into nonempty blocks. -/
abbrev Partition (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))

/-- An alignment of `n` sequences at `L` sites: to each sequence `i : Fin n` and site `j : Fin L`
it assigns one of the `r j + 1` variants of site `j` (writing `r j + 1` keeps every Dirichlet
parameter vector nonempty). -/
abbrev Alignment (n L : ℕ) (r : Fin L → ℕ) :=
  Fin n → (j : Fin L) → Fin (r j + 1)

def partitionsWith (n k : ℕ) : Finset (Partition n) :=
  Finset.univ.filter fun S ↦ S.parts.card = k

def variantCount {n L : ℕ} {r : Fin L → ℕ} (x : Alignment n L r)
    (c : Finset (Fin n)) (j : Fin L) (a : Fin (r j + 1)) : ℕ :=
  (c.filter fun i ↦ x i j = a).card

def siteCount {n L : ℕ} {r : Fin L → ℕ} (x : Alignment n L r)
    (c : Finset (Fin n)) (j : Fin L) : ℕ :=
  ∑ a, variantCount x c j a

noncomputable def partitionPrior {n : ℕ} (K : ℕ) (S : Partition n) : ℝ :=
  if 1 ≤ S.parts.card ∧ S.parts.card ≤ K then
    (K : ℝ)⁻¹ * (Nat.stirlingSecond n S.parts.card : ℝ)⁻¹
  else 0

abbrev Frequencies {n L : ℕ} (r : Fin L → ℕ) (S : Partition n) :=
  S.parts → (j : Fin L) → (Fin (r j + 1) → ℝ)

/-- Independent Dirichlet frequency vectors for every block and site. -/
noncomputable def frequencyPrior {n L : ℕ} {r : Fin L → ℕ}
    (α : (j : Fin L) → Fin (r j + 1) → ℝ) (S : Partition n) :
    Measure (Frequencies r S) :=
  Measure.pi fun _ : S.parts ↦ Measure.pi fun j ↦ dirichletMeasure (α j)

/-- Likelihood of the individual observations, conditional on the frequency vectors. -/
noncomputable def sequenceLikelihood {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (S : Partition n) (θ : Frequencies r S) : ℝ≥0∞ :=
  ∏ c : S.parts, ∏ j : Fin L, ∏ i ∈ c.val, ENNReal.ofReal (θ c j (x i j))

noncomputable def marginalLikelihood {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (S : Partition n) : ℝ≥0∞ :=
  ∫⁻ θ, sequenceLikelihood x S θ ∂frequencyPrior α S

noncomputable def gammaLikelihood {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (S : Partition n) : ℝ :=
  ∏ c : S.parts, ∏ j : Fin L,
    (Real.Gamma (∑ a, α j a) /
      Real.Gamma ((∑ a, α j a) + siteCount x c.val j)) *
      ∏ a, Real.Gamma (α j a + variantCount x c.val j a) / Real.Gamma (α j a)

noncomputable def posteriorWeight {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (K : ℕ) (S : Partition n) : ℝ :=
  (marginalLikelihood x α S).toReal * partitionPrior K S

noncomputable def evidence {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ) (K : ℕ) : ℝ :=
  ∑ S : Partition n, posteriorWeight x α K S

noncomputable def posterior {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (K : ℕ) (S : Partition n) : ℝ :=
  posteriorWeight x α K S / evidence x α K

noncomputable def polymorphicSites {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (c : Finset (Fin n)) : Finset (Fin L) := by
  classical
  exact Finset.univ.filter fun j ↦ ∃ i ∈ c, ∃ i' ∈ c, x i j ≠ x i' j

private noncomputable def labelingMap (n q : ℕ)
    (p : Σ S : Partition n, S.parts ↪ Fin q) : Fin n → Fin q :=
  fun i ↦ p.2 ⟨p.1.part i, p.1.part_mem.mpr (Finset.mem_univ _)⟩

private theorem labelingMap_eq (n q : ℕ) (S : Partition n) (g : S.parts ↪ Fin q)
    (i j : Fin n) :
    labelingMap n q ⟨S, g⟩ i = labelingMap n q ⟨S, g⟩ j ↔ S.part i = S.part j := by
  constructor
  · intro h
    exact congrArg Subtype.val (g.injective h)
  · intro h
    exact congrArg g (Subtype.ext h)

private theorem labeling_fiber (n q : ℕ) (S : Partition n) (g : S.parts ↪ Fin q)
    (c : Finset (Fin n)) (hc : c ∈ S.parts) (i : Fin n) (hi : i ∈ c) :
    c = Finset.univ.filter fun j ↦ labelingMap n q ⟨S, g⟩ j = labelingMap n q ⟨S, g⟩ i := by
  classical
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, labelingMap_eq]
  rw [← S.part_eq_of_mem hc hi]
  exact S.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)

private theorem labeling_parts (n q : ℕ) (S : Partition n) (g : S.parts ↪ Fin q) :
    S.parts = Finset.univ.image (fun i ↦ Finset.univ.filter fun j ↦
      labelingMap n q ⟨S, g⟩ j = labelingMap n q ⟨S, g⟩ i) := by
  classical
  ext c
  constructor
  · intro hc
    obtain ⟨i, hi⟩ := S.nonempty_of_mem_parts hc
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (labeling_fiber n q S g c hc i hi).symm⟩
  · intro hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    rw [← labeling_fiber n q S g (S.part i) (S.part_mem.mpr (Finset.mem_univ _)) i
      (S.mem_part (Finset.mem_univ _))]
    exact S.part_mem.mpr (Finset.mem_univ _)

private theorem labelingMap_injective (n q : ℕ) : Function.Injective (labelingMap n q) := by
  classical
  rintro ⟨S, g⟩ ⟨T, h⟩ heq
  have hST : S = T := by
    apply Finpartition.ext
    rw [labeling_parts n q S g, labeling_parts n q T h, heq]
  subst T
  have hgh : g = h := by
    apply Function.Embedding.ext
    intro c
    obtain ⟨i, hi⟩ := S.nonempty_of_mem_parts c.property
    have hp : (⟨S.part i, S.part_mem.mpr (Finset.mem_univ _)⟩ : S.parts) = c :=
      Subtype.ext (S.part_eq_of_mem c.property hi)
    have hx := congrFun heq i
    change g ⟨S.part i, S.part_mem.mpr (Finset.mem_univ _)⟩ =
      h ⟨S.part i, S.part_mem.mpr (Finset.mem_univ _)⟩ at hx
    simpa only [hp] using hx
  subst h
  rfl

private theorem labelingMap_surjective (n q : ℕ) : Function.Surjective (labelingMap n q) := by
  classical
  intro f
  let S : Partition n := Finpartition.ofSetoid (Setoid.ker f)
  have hpart (i : Fin n) : S.part i = Finset.univ.filter fun j ↦ f j = f i := by
    ext j
    simp only [S, Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact eq_comm
  let rep (c : S.parts) : Fin n := Classical.choose (S.nonempty_of_mem_parts c.property)
  have hrep (c : S.parts) : rep c ∈ c.val := Classical.choose_spec
    (S.nonempty_of_mem_parts c.property)
  have hpc (c : S.parts) : S.part (rep c) = c.val := S.part_eq_of_mem c.property (hrep c)
  let g : S.parts ↪ Fin q :=
    ⟨fun c ↦ f (rep c), fun c d h ↦ Subtype.ext (by
      rw [← hpc c, ← hpc d, hpart, hpart]
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h])⟩
  refine ⟨⟨S, g⟩, funext fun i ↦ ?_⟩
  let c : S.parts := ⟨S.part i, S.part_mem.mpr (Finset.mem_univ _)⟩
  change f (rep c) = f i
  have hi : rep c ∈ S.part i := hrep c
  rw [hpart] at hi
  exact (Finset.mem_filter.mp hi).2

private theorem partition_polynomial (n q : ℕ) :
    q ^ n = ∑ k ∈ Finset.range (n + 1), (partitionsWith n k).card * q.descFactorial k := by
  classical
  have h := Fintype.card_congr (Equiv.ofBijective (labelingMap n q)
    ⟨labelingMap_injective n q, labelingMap_surjective n q⟩)
  simp only [Fintype.card_sigma, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_coe, Fintype.card_fun] at h
  rw [← h]
  have hf := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.range (n + 1)) (g := fun S : Partition n ↦ S.parts.card)
    (fun S _ ↦ Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le S.card_parts_le_card))
    (fun S ↦ q.descFactorial S.parts.card)
  rw [← hf]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl (fun S hS ↦ congrArg (q.descFactorial)
    (Finset.mem_filter.mp hS).2), Finset.sum_const, nsmul_eq_mul]
  rfl

private theorem partition_count (n k : ℕ) :
    (partitionsWith n k).card = Nat.stirlingSecond n k := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k ≤ n
    · have htotal := (partition_polynomial n k).symm.trans
        (Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k n)
      have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hrest : (∑ j ∈ (Finset.range (n + 1)).erase k,
          (partitionsWith n j).card * k.descFactorial j) =
          ∑ j ∈ (Finset.range (n + 1)).erase k,
            Nat.stirlingSecond n j * k.descFactorial j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        by_cases hjk : j < k
        · rw [ih j hjk]
        · have hkj : k < j := by have := (Finset.mem_erase.mp hj).1; omega
          rw [Nat.descFactorial_of_lt hkj, mul_zero, mul_zero]
      rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem, hrest] at htotal
      exact Nat.eq_of_mul_eq_mul_right (by rw [Nat.descFactorial_self]; exact Nat.factorial_pos k)
        (Nat.add_left_cancel htotal)
    · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro S hS
      have hc := (Finset.mem_filter.mp hS).2
      have hb := S.card_parts_le_card
      simp only [Finset.card_univ, Fintype.card_fin] at hb
      omega

private noncomputable def stirlingSum (n k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k - i : ℕ) : ℝ) ^ n

private theorem stirlingSum_split (n k : ℕ) :
    (∑ i ∈ Finset.range (k + 2),
      (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k + 1 - i : ℕ) : ℝ) ^ n) =
      stirlingSum n (k + 1) + stirlingSum n k := by
  unfold stirlingSum
  rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ (k + 1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, pow_succ,
    Nat.add_sub_add_right, Nat.choose_zero_right, Nat.cast_one, pow_zero,
    one_mul, Nat.sub_zero]
  simp only [mul_add]
  ring_nf
  simp only [Nat.succ_eq_add_one, Nat.add_comm 1, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  ring

private theorem stirlingSum_recurrence (n k : ℕ) :
    stirlingSum (n + 1) (k + 1) =
      (k + 1 : ℝ) * (stirlingSum n (k + 1) + stirlingSum n k) := by
  rw [← stirlingSum_split]
  unfold stirlingSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hchoose := congrArg (fun v : ℕ ↦ (v : ℝ)) (Nat.choose_mul_succ_eq k i)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hchoose
  rw [pow_succ]
  have hmul := congrArg (fun z : ℝ ↦ (-1 : ℝ) ^ i * z * ((k + 1 - i : ℕ) : ℝ) ^ n) hchoose
  nlinarith only [hmul]

private theorem stirlingSum_eq (n k : ℕ) :
    stirlingSum n k = (k.factorial : ℝ) * (Nat.stirlingSecond n k : ℝ) := by
  induction n generalizing k with
  | zero =>
    have h := congrArg (fun z : ℤ ↦ (z : ℝ)) (Int.alternating_sum_range_choose (n := k))
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast] at h
    cases k with
    | zero => simp [stirlingSum, Nat.stirlingSecond]
    | succ k => simpa [stirlingSum, Nat.stirlingSecond, pow_zero] using h
  | succ n ih =>
    cases k with
    | zero => simp [stirlingSum, Nat.stirlingSecond]
    | succ k =>
      rw [stirlingSum_recurrence, ih, ih, Nat.stirlingSecond_succ_succ,
        Nat.factorial_succ]
      push_cast
      ring

private theorem stirling_formula (n k : ℕ) :
    (Nat.stirlingSecond n k : ℝ) = (k.factorial : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k - i : ℕ) : ℝ) ^ n := by
  change (Nat.stirlingSecond n k : ℝ) = (k.factorial : ℝ)⁻¹ * stirlingSum n k
  rw [stirlingSum_eq]
  field_simp

private theorem parts_bounds (n : ℕ) (hn : 0 < n) (S : Partition n) :
    1 ≤ S.parts.card ∧ S.parts.card ≤ n := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  exact ⟨Finset.card_pos.mpr (S.parts_nonempty hnonempty.ne_empty),
    by simpa using S.card_parts_le_card⟩

private theorem siteCount_eq {n L : ℕ} {r : Fin L → ℕ} (x : Alignment n L r)
    (c : Finset (Fin n)) (j : Fin L) : siteCount x c j = c.card := by
  classical
  simpa [siteCount, variantCount] using
    (Finset.card_eq_sum_card_fiberwise (s := c) (t := Finset.univ)
      (f := fun i ↦ x i j) (fun _ _ ↦ Finset.mem_univ _)).symm

private theorem sequenceLikelihood_eq {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (S : Partition n) (θ : Frequencies r S) :
    sequenceLikelihood x S θ =
      ∏ c : S.parts, ∏ j : Fin L, ∏ a,
        ENNReal.ofReal (θ c j a) ^ variantCount x c.val j a := by
  classical
  unfold sequenceLikelihood
  refine Finset.prod_congr rfl fun c _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  simpa [variantCount] using
    (Finset.prod_fiberwise' c.val (fun i ↦ x i j) (fun a ↦ ENNReal.ofReal (θ c j a))).symm

private theorem frequencyPrior_probability {n L : ℕ} {r : Fin L → ℕ}
    (α : (j : Fin L) → Fin (r j + 1) → ℝ) (hα : ∀ j a, 0 < α j a)
    (S : Partition n) : IsProbabilityMeasure (frequencyPrior α S) := by
  let : ∀ j, IsProbabilityMeasure (dirichletMeasure (α j)) :=
    fun j ↦ isProbabilityMeasure_dirichletMeasure (hα j)
  unfold frequencyPrior
  infer_instance

/-- For positive Dirichlet parameters `α` and counts `q`,
`∫ ∏ₐ θₐ ^ qₐ dDir(α)(θ) = B(α + q) / B(α)`, where `B` is the multivariate Beta function
`multiBeta`. -/
theorem siteIntegral_eq_multiBeta {m : ℕ} (α : Fin (m + 1) → ℝ)
    (q : Fin (m + 1) → ℕ) (hα : ∀ a, 0 < α a) :
    (∫⁻ θ, ∏ a, ENNReal.ofReal (θ a) ^ q a ∂dirichletMeasure α) =
      ENNReal.ofReal (multiBeta (fun a ↦ α a + q a) / multiBeta α) := by
  have : IsProbabilityMeasure (dirichletMeasure (fun a ↦ α a + q a)) :=
    isProbabilityMeasure_dirichletMeasure (fun a ↦ by have := hα a; positivity)
  have h := congrArg (fun μ : Measure (Fin (m + 1) → ℝ) ↦ μ Set.univ)
    (withDensity_prod_pow_dirichletMeasure hα q)
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_apply, measure_univ, smul_eq_mul, mul_one] using h

private theorem lintegral_pi_product (ι : Type*) [Fintype ι] (X : ι → Type*)
    [∀ i, MeasurableSpace (X i)] (μ : (i : ι) → Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (f : (i : ι) → X i → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ θ, ∏ i, f i (θ i) ∂Measure.pi μ) = ∏ i, ∫⁻ t, f i t ∂μ i := by
  classical
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi μ) Finset.univ
    (fun i (θ : (i : ι) → X i) ↦ f i (θ i))
    (iIndepFun_pi (μ := μ) (X := f) (fun i ↦ (hf i).aemeasurable))
    (fun i ↦ (hf i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (measurePreserving_eval μ i).lintegral_comp (hf i)

private theorem gamma_factor (d : ℕ) (α : Fin (d + 1) → ℝ)
    (hα : ∀ a, 0 < α a) (v : Fin (d + 1) → ℕ) :
    multiBeta (fun a ↦ α a + v a) / multiBeta α =
      (Real.Gamma (∑ a, α a) / Real.Gamma ((∑ a, α a) + ∑ a, v a)) *
        ∏ a, Real.Gamma (α a + v a) / Real.Gamma (α a) := by
  have hsum : 0 < ∑ a, α a := Finset.sum_pos (fun a _ ↦ hα a) Finset.univ_nonempty
  have hsumv : 0 < ∑ a, (α a + v a) :=
    Finset.sum_pos (fun a _ ↦ add_pos_of_pos_of_nonneg (hα a) (Nat.cast_nonneg _))
      Finset.univ_nonempty
  have hprod : 0 < ∏ a, Real.Gamma (α a) :=
    Finset.prod_pos fun a _ ↦ Real.Gamma_pos_of_pos (hα a)
  simp only [multiBeta, Finset.sum_add_distrib, ← Nat.cast_sum, Finset.prod_div_distrib]
  field_simp

private theorem marginalLikelihood_eq {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (hα : ∀ j a, 0 < α j a) (S : Partition n) :
    marginalLikelihood x α S = ENNReal.ofReal (gammaLikelihood x α S) := by
  classical
  let : ∀ j, IsProbabilityMeasure (dirichletMeasure (α j)) :=
    fun j ↦ isProbabilityMeasure_dirichletMeasure (hα j)
  unfold marginalLikelihood
  simp_rw [sequenceLikelihood_eq]
  unfold frequencyPrior
  have hsites (c : S.parts) :
      (∫⁻ θ : (j : Fin L) → (Fin (r j + 1) → ℝ),
        ∏ j, ∏ a, ENNReal.ofReal (θ j a) ^ variantCount x c.val j a
        ∂Measure.pi fun j ↦ dirichletMeasure (α j)) =
        ∏ j, ENNReal.ofReal (multiBeta (fun a ↦ α j a + variantCount x c.val j a) /
          multiBeta (α j)) := by
    rw [lintegral_pi_product (Fin L) (fun j ↦ Fin (r j + 1) → ℝ)
      (fun j ↦ dirichletMeasure (α j))
      (fun j θ ↦ ∏ a, ENNReal.ofReal (θ a) ^ variantCount x c.val j a)
      (fun j ↦ measurable_prod_ofReal_pow _)]
    simp_rw [siteIntegral_eq_multiBeta _ _ (hα _)]
  rw [lintegral_pi_product S.parts (fun _ ↦ (j : Fin L) → (Fin (r j + 1) → ℝ))
    (fun _ ↦ Measure.pi fun j ↦ dirichletMeasure (α j))
    (fun c θ ↦ ∏ j, ∏ a, ENNReal.ofReal (θ j a) ^ variantCount x c.val j a)
    (fun c ↦ Finset.measurable_prod _ fun j _ ↦
      (measurable_prod_ofReal_pow _).comp (measurable_pi_apply j))]
  simp_rw [hsites]
  unfold gammaLikelihood siteCount
  simp_rw [← gamma_factor _ _ (hα _)]
  have hpos (c : S.parts) (j : Fin L) :
      0 ≤ multiBeta (fun a ↦ α j a + variantCount x c.val j a) / multiBeta (α j) := by
    exact (div_pos (multiBeta_pos (fun a ↦
      add_pos_of_pos_of_nonneg (hα j a) (Nat.cast_nonneg _)) (Nat.succ_ne_zero _))
      (multiBeta_pos (hα j) (Nat.succ_ne_zero _))).le
  rw [ENNReal.ofReal_prod_of_nonneg (fun c _ ↦ Finset.prod_nonneg fun j _ ↦ hpos c j)]
  exact Finset.prod_congr rfl fun c _ ↦
    (ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ hpos c j)).symm

private theorem gammaLikelihood_pos {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (hα : ∀ j a, 0 < α j a) (S : Partition n) : 0 < gammaLikelihood x α S := by
  unfold gammaLikelihood
  refine Finset.prod_pos fun c _ ↦ Finset.prod_pos fun j _ ↦ ?_
  have hsum : 0 < ∑ a, α j a := Finset.sum_pos (fun a _ ↦ hα j a) Finset.univ_nonempty
  exact mul_pos (div_pos (Real.Gamma_pos_of_pos hsum)
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hsum (Nat.cast_nonneg _))))
    (Finset.prod_pos fun a _ ↦ div_pos
      (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (hα j a) (Nat.cast_nonneg _)))
      (Real.Gamma_pos_of_pos (hα j a)))

private theorem polymorphicSites_mono {n L : ℕ} {r : Fin L → ℕ} (x : Alignment n L r)
    (c : Finset (Fin n)) :
    polymorphicSites x c ⊆ polymorphicSites x Finset.univ ∧
      (polymorphicSites x c).card ≤ (polymorphicSites x Finset.univ).card := by
  classical
  have h : polymorphicSites x c ⊆ polymorphicSites x Finset.univ := by
    intro j hj
    obtain ⟨_, i, _, i', _, hi⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Finset.mem_univ _, i',
      Finset.mem_univ _, hi⟩
  exact ⟨h, Finset.card_le_card h⟩

private theorem stirling_pos (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    0 < Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => simp [Nat.stirlingSecond_one_right]
      | succ k =>
        rw [Nat.stirlingSecond_succ_succ]
        have := ih (k + 1) (by omega) (by omega)
        omega

private theorem stirling_two_aux (n : ℕ) : Nat.stirlingSecond (n + 1) 2 + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_one_right, pow_succ]
    change 2 * Nat.stirlingSecond (n + 1) 2 + 1 + 1 = 2 ^ n * 2
    omega

private theorem stirling_special (n : ℕ) (hn : 1 ≤ n) :
    Nat.stirlingSecond n 1 = 1 ∧ Nat.stirlingSecond n 2 = 2 ^ (n - 1) - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := stirling_two_aux m
  simpa [Nat.add_comm] using
    And.intro (Nat.stirlingSecond_one_right m) (show Nat.stirlingSecond (m + 1) 2 =
      2 ^ m - 1 by omega)

private theorem prior_nonneg {n : ℕ} (K : ℕ) (S : Partition n) :
    0 ≤ partitionPrior K S := by
  unfold partitionPrior
  split_ifs <;> positivity

private theorem prior_formula {n : ℕ} (K : ℕ) (hn : 0 < n) (S : Partition n)
    (hS : S.parts.card ≤ K) :
    partitionPrior K S = (K : ℝ)⁻¹ * (Nat.stirlingSecond n S.parts.card : ℝ)⁻¹ := by
  simp [partitionPrior, (parts_bounds n hn S).1, hS]

private theorem prior_fiber {n : ℕ} (K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n)
    (hcount : ∀ k, (partitionsWith n k).card = Nat.stirlingSecond n k)
    (k : ℕ) (hk : k ∈ Finset.Icc 1 K) :
    (∑ S ∈ partitionsWith n k, partitionPrior K S) = (K : ℝ)⁻¹ ∧
      ∀ S ∈ partitionsWith n k,
        partitionPrior K S / (K : ℝ)⁻¹ = (Nat.stirlingSecond n k : ℝ)⁻¹ := by
  classical
  have hk' := Finset.mem_Icc.mp hk
  have hs : (Nat.stirlingSecond n k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (stirling_pos n k hk'.1 (hk'.2.trans hKn)).ne'
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval (S : Partition n) (hS : S ∈ partitionsWith n k) :
      partitionPrior K S = (K : ℝ)⁻¹ * (Nat.stirlingSecond n k : ℝ)⁻¹ := by
    have hc := (Finset.mem_filter.mp hS).2
    simp [partitionPrior, hc, hk'.1, hk'.2]
  constructor
  · rw [Finset.sum_congr rfl (fun S hS ↦ hval S hS), Finset.sum_const,
      nsmul_eq_mul, hcount]
    field_simp
  · intro S hS
    rw [hval S hS]
    field_simp

private theorem prior_sum {n : ℕ} (K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n)
    (hcount : ∀ k, (partitionsWith n k).card = Nat.stirlingSecond n k) :
    (∑ S : Partition n, partitionPrior K S) = 1 := by
  classical
  have hfilter :
      (∑ S ∈ Finset.univ.filter (fun S : Partition n ↦ S.parts.card ∈ Finset.Icc 1 K),
        partitionPrior K S) = ∑ S : Partition n, partitionPrior K S := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS ↦ ?_
    have h : ¬(1 ≤ S.parts.card ∧ S.parts.card ≤ K) := by simpa using hS
    unfold partitionPrior
    rw [ite_eq_right h]
  rw [← hfilter, ← Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.Icc 1 K)
    (fun S : Partition n ↦ S.parts.card) (partitionPrior K)]
  change (∑ k ∈ Finset.Icc 1 K, ∑ S ∈ partitionsWith n k, partitionPrior K S) = 1
  rw [Finset.sum_congr rfl (fun k hk ↦ (prior_fiber K hK hKn hcount k hk).1)]
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Nat.card_Icc, hKr]

private theorem posterior_properties {n L : ℕ} {r : Fin L → ℕ}
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n) (hα : ∀ j a, 0 < α j a) :
    0 < evidence x α K ∧
      (∀ S : Partition n, 0 ≤ posterior x α K S) ∧
      (∑ S : Partition n, posterior x α K S) = 1 ∧
      ∀ S : Partition n, posterior x α K S =
        (evidence x α K)⁻¹ * (marginalLikelihood x α S).toReal * partitionPrior K S := by
  classical
  have hn : 0 < n := lt_of_lt_of_le (by omega) hKn
  have hm (S : Partition n) : (marginalLikelihood x α S).toReal = gammaLikelihood x α S := by
    rw [marginalLikelihood_eq x α hα S,
      ENNReal.toReal_ofReal (gammaLikelihood_pos x α hα S).le]
  have hw (S : Partition n) : 0 ≤ posteriorWeight x α K S :=
    mul_nonneg ENNReal.toReal_nonneg (prior_nonneg K S)
  let S₀ : Partition n := Finpartition.indiscrete
    (by simpa using (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩ :
      (Finset.univ : Finset (Fin n)).Nonempty).ne_empty)
  have hS₀ : S₀.parts.card = 1 := by simp [S₀]
  have hp₀ : 0 < partitionPrior K S₀ := by
    rw [prior_formula K hn S₀ (by simpa [hS₀] using hK), hS₀,
      (stirling_special n (by omega)).1]
    positivity
  have he : 0 < evidence x α K := by
    apply Finset.sum_pos' (fun S _ ↦ hw S)
    exact ⟨S₀, Finset.mem_univ _, by
      unfold posteriorWeight
      rw [hm]
      exact mul_pos (gammaLikelihood_pos x α hα S₀) hp₀⟩
  refine ⟨he, fun S ↦ div_nonneg (hw S) he.le, ?_, ?_⟩
  · simp only [posterior, ← Finset.sum_div]
    change evidence x α K / evidence x α K = 1
    exact div_self he.ne'
  · intro S
    unfold posterior posteriorWeight
    ring

private theorem stirling_logconcave (n k : ℕ) :
    Nat.stirlingSecond n k * Nat.stirlingSecond n (k + 2) ≤
      Nat.stirlingSecond n (k + 1) ^ 2 := by
  induction n generalizing k with
  | zero => cases k <;> simp [Nat.stirlingSecond]
  | succ n ih =>
    cases k with
    | zero => simp [Nat.stirlingSecond_succ_zero]
    | succ k =>
      have hl := ih k
      have hr := ih (k + 1)
      norm_num only [Nat.add_assoc] at hr
      have hcross : Nat.stirlingSecond n k * Nat.stirlingSecond n (k + 3) ≤
          Nat.stirlingSecond n (k + 1) * Nat.stirlingSecond n (k + 2) := by
        by_cases hd : Nat.stirlingSecond n (k + 3) = 0
        · simp [hd]
        · have hkn : k + 3 ≤ n := by
            by_contra h
            exact hd (Nat.stirlingSecond_eq_zero_of_lt (by omega))
          have hb := stirling_pos n (k + 1) (by omega) (by omega)
          have hc := stirling_pos n (k + 2) (by omega) (by omega)
          have hmul := Nat.mul_le_mul hl hr
          by_contra h
          have hlt := mul_lt_mul_of_pos_right (show
            Nat.stirlingSecond n (k + 1) * Nat.stirlingSecond n (k + 2) <
              Nat.stirlingSecond n k * Nat.stirlingSecond n (k + 3) by omega)
            (mul_pos hb hc)
          nlinarith only [hmul, hlt]
      have h1 := Nat.mul_le_mul_left ((k + 1) * (k + 3)) hr
      have h2 := Nat.mul_le_mul_left (k + 3) hcross
      norm_num only [Nat.add_assoc] at *
      rw [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_succ,
        Nat.stirlingSecond_succ_succ]
      norm_num only [Nat.add_assoc]
      nlinarith only [hl, h1, h2]

private theorem stirling_tail (n k : ℕ)
    (hstep : Nat.stirlingSecond n (k + 1) ≤ Nat.stirlingSecond n k) :
    AntitoneOn (Nat.stirlingSecond n) (Set.Icc k n) := by
  have hdesc (j : ℕ) (hkj : k ≤ j) :
      j < n → Nat.stirlingSecond n (j + 1) ≤ Nat.stirlingSecond n j := by
    induction j, hkj using Nat.le_induction with
    | base => exact fun _ ↦ hstep
    | succ j hkj ih =>
      intro hj
      have hprev := ih (by omega)
      have hp := stirling_pos n (j + 1) (by omega) (by omega)
      have hl := stirling_logconcave n j
      change Nat.stirlingSecond n (j + 2) ≤ Nat.stirlingSecond n (j + 1)
      nlinarith
  apply antitoneOn_of_succ_le Set.ordConnected_Icc
  intro j _ hj hj'
  exact hdesc j hj.1 (by simpa using hj'.2)

private theorem stirling_mode {n : ℕ} (K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
      (∀ k ∈ Set.Icc 1 n, Nat.stirlingSecond n k ≤ Nat.stirlingSecond n m) ∧
      (∀ k ∈ Set.Icc 1 n, Nat.stirlingSecond n k = Nat.stirlingSecond n m → m ≤ k) ∧
      StrictMonoOn (Nat.stirlingSecond n) (Set.Icc 1 m) ∧
      AntitoneOn (Nat.stirlingSecond n) (Set.Icc m n) ∧
      ∀ S T : Partition n, S.parts.card < T.parts.card → T.parts.card ≤ K →
        T.parts.card ≤ m → partitionPrior K T < partitionPrior K S := by
  classical
  have hn : 1 ≤ n := hK.trans hKn
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n)
    (Nat.stirlingSecond n) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  let s := (Finset.Icc 1 n).filter fun k ↦ Nat.stirlingSecond n k = Nat.stirlingSecond n m₀
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image s id
    ⟨m₀, Finset.mem_filter.mpr ⟨hm₀, rfl⟩⟩
  have hmb := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
  have hmeq := (Finset.mem_filter.mp hm).2
  have hglobal (k : ℕ) (hk : k ∈ Set.Icc 1 n) :
      Nat.stirlingSecond n k ≤ Nat.stirlingSecond n m := by
    rw [hmeq]
    exact hmax k (Finset.mem_Icc.mpr hk)
  have hleast (k : ℕ) (hk : k ∈ Set.Icc 1 n)
      (heq : Nat.stirlingSecond n k = Nat.stirlingSecond n m) : m ≤ k :=
    hmin k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk, heq.trans hmeq⟩)
  have hstrict : StrictMonoOn (Nat.stirlingSecond n) (Set.Icc 1 m) := by
    apply strictMonoOn_of_lt_succ Set.ordConnected_Icc
    intro k _ hk hk'
    change Nat.stirlingSecond n k < Nat.stirlingSecond n (k + 1)
    by_contra h
    have ht := stirling_tail n k (by omega)
    have hle := ht ⟨le_rfl, hk.2.trans hmb.2⟩ ⟨hk.2, hmb.2⟩ hk.2
    have heq : Nat.stirlingSecond n k = Nat.stirlingSecond n m :=
      le_antisymm (hglobal k ⟨hk.1, hk.2.trans hmb.2⟩) hle
    have := hleast k ⟨hk.1, hk.2.trans hmb.2⟩ heq
    have : k + 1 ≤ m := by simpa using hk'.2
    omega
  have hstep : Nat.stirlingSecond n (m + 1) ≤ Nat.stirlingSecond n m := by
    by_cases h : m < n
    · exact hglobal (m + 1) ⟨by omega, by omega⟩
    · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _
  refine ⟨m, hmb.1, hmb.2, hglobal, hleast, hstrict,
    stirling_tail n m hstep, ?_⟩
  intro S T hST hTK hTm
  have hS := parts_bounds n (by omega) S
  have hT := parts_bounds n (by omega) T
  have hs := stirling_pos n S.parts.card hS.1 hS.2
  have ht := stirling_pos n T.parts.card hT.1 hT.2
  have hst := hstrict ⟨hS.1, hST.le.trans hTm⟩ ⟨hT.1, hTm⟩ hST
  rw [prior_formula K (by omega) T hTK,
    prior_formula K (by omega) S (hST.le.trans hTK)]
  exact mul_lt_mul_of_pos_left
    ((inv_lt_inv₀ (Nat.cast_pos.mpr ht) (Nat.cast_pos.mpr hs)).mpr (Nat.cast_lt.mpr hst))
    (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))

/-- The hierBAPS model for aligned sequences: the cluster count is uniform on `1,…,K`,
conditionally each unlabeled partition is uniform, and integrating independent Dirichlet
frequency vectors gives the displayed Gamma-product likelihood and a normalized posterior
proportional to likelihood times prior. Variant counts are derived from the observations;
the conditional likelihood is a product of individual categorical probabilities and contains
no multinomial count coefficients. The hypotheses require `1 ≤ K ≤ n`, nonempty site
alphabets (represented as `Fin (r j + 1)`), and strictly positive Dirichlet parameters.

The Stirling partition counts satisfy the alternating-sum formula and are strictly increasing
up to their least maximizer on `1,…,n`, then nonincreasing. Per-partition prior mass strictly
decreases with the number of blocks up to the smaller of `K` and that least maximizer.
Restricting to a first-stage block
cannot add polymorphic sites. The source describes improved resolution of nested lineages
and stochastic posterior maximization as biological and computational context; neither an
unconditional power improvement nor convergence of a search algorithm is asserted here.

Source: L. Cheng, T. R. Connor, J. Sirén, D. M. Aanensen, and J. Corander,
"Hierarchical and spatially explicit clustering of DNA sequences with BAPS software",
Molecular Biology and Evolution (2013), Materials and Methods and Results,
https://doi.org/10.1093/molbev/mst028. -/
public theorem uniformOnK_dirichlet_clustering (n L K : ℕ) (r : Fin L → ℕ)
    (x : Alignment n L r) (α : (j : Fin L) → Fin (r j + 1) → ℝ)
    (hK : 1 ≤ K) (hKn : K ≤ n) (hα : ∀ j a, 0 < α j a) :
    (∀ k : ℕ, (partitionsWith n k).card = Nat.stirlingSecond n k ∧
      (Nat.stirlingSecond n k : ℝ) = (k.factorial : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k - i : ℕ) : ℝ) ^ n) ∧
    (∀ S : Partition n, 1 ≤ S.parts.card ∧ S.parts.card ≤ n) ∧
    (∀ (c : Finset (Fin n)) (j : Fin L), siteCount x c j = c.card) ∧
    ((∀ S : Partition n, 0 ≤ partitionPrior K S) ∧
      (∑ S : Partition n, partitionPrior K S) = 1) ∧
    (∀ k ∈ Finset.Icc 1 K,
      (∑ S ∈ partitionsWith n k, partitionPrior K S) = (K : ℝ)⁻¹ ∧
      ∀ S ∈ partitionsWith n k,
        partitionPrior K S / (K : ℝ)⁻¹ = (Nat.stirlingSecond n k : ℝ)⁻¹) ∧
    (∀ S : Partition n, S.parts.card ≤ K →
      partitionPrior K S = (K : ℝ)⁻¹ * (Nat.stirlingSecond n S.parts.card : ℝ)⁻¹) ∧
    (∀ (S : Partition n) (θ : Frequencies r S), sequenceLikelihood x S θ =
      ∏ c : S.parts, ∏ j : Fin L, ∏ a,
        ENNReal.ofReal (θ c j a) ^ variantCount x c.val j a) ∧
    (∀ S : Partition n, IsProbabilityMeasure (frequencyPrior α S)) ∧
    (∀ S : Partition n, marginalLikelihood x α S = ENNReal.ofReal (gammaLikelihood x α S)) ∧
    (0 < evidence x α K ∧
      (∀ S : Partition n, 0 ≤ posterior x α K S) ∧
      (∑ S : Partition n, posterior x α K S) = 1 ∧
      ∀ S : Partition n, posterior x α K S =
        (evidence x α K)⁻¹ * (marginalLikelihood x α S).toReal * partitionPrior K S) ∧
    (∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
      (∀ k ∈ Set.Icc 1 n, Nat.stirlingSecond n k ≤ Nat.stirlingSecond n m) ∧
      (∀ k ∈ Set.Icc 1 n, Nat.stirlingSecond n k = Nat.stirlingSecond n m → m ≤ k) ∧
      StrictMonoOn (Nat.stirlingSecond n) (Set.Icc 1 m) ∧
      AntitoneOn (Nat.stirlingSecond n) (Set.Icc m n) ∧
      ∀ S T : Partition n, S.parts.card < T.parts.card → T.parts.card ≤ K →
        T.parts.card ≤ m → partitionPrior K T < partitionPrior K S) ∧
    (Nat.stirlingSecond n 1 = 1 ∧ Nat.stirlingSecond n 2 = 2 ^ (n - 1) - 1) ∧
    (∀ c : Finset (Fin n),
      polymorphicSites x c ⊆ polymorphicSites x Finset.univ ∧
      (polymorphicSites x c).card ≤ (polymorphicSites x Finset.univ).card)
    := by
  classical
  have hn : 0 < n := lt_of_lt_of_le (by omega) hKn
  have hcounts : ∀ k : ℕ, (partitionsWith n k).card = Nat.stirlingSecond n k ∧
      (Nat.stirlingSecond n k : ℝ) = (k.factorial : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k - i : ℕ) : ℝ) ^ n :=
    fun k ↦ ⟨partition_count n k, stirling_formula n k⟩
  exact ⟨hcounts, parts_bounds n hn, siteCount_eq x,
    ⟨prior_nonneg K, prior_sum K hK hKn (fun k ↦ (hcounts k).1)⟩,
    prior_fiber K hK hKn (fun k ↦ (hcounts k).1), prior_formula K hn,
    sequenceLikelihood_eq x, frequencyPrior_probability α hα,
    marginalLikelihood_eq x α hα, posterior_properties x α K hK hKn hα,
    stirling_mode K hK hKn, stirling_special n (by omega), polymorphicSites_mono x⟩

end WantedExt.Biology.UniformOnKClusteringWanted
