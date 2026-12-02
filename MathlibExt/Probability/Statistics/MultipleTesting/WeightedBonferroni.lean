/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.Adaptive.AlphaSpending
public import MathlibExt.Probability.Statistics.MultipleTesting.Bonferroni

/-!
# The weighted Bonferroni procedure controls the family-wise error rate

Let `x : Fin m → ℝ` be the observed p-values of `m` hypotheses and `w : Fin m → ℝ` weights. At
level `α`, the weighted Bonferroni procedure rejects the hypotheses `j` with
`x j ≤ α * w j / m` (`weightedBonferroniRejections α w x`). The rule is stated through these
thresholds, so that a hypothesis of weight `0` has threshold `0`. For `w j > 0` it rejects `j`
exactly when the weighted p-value `x j / w j` is at most `α / m`
(`mem_weightedBonferroniRejections_iff_div_le`). With every weight equal to `1` it is the
Bonferroni procedure (`weightedBonferroniRejections_one`).

Let `μ` be a measure, `p : Fin m → Ω → ℝ` the p-values as functions of the outcome, and `H0` the
set of true nulls, each `p j` with `j ∈ H0` a valid p-value under `μ` (`IsValidPValue`). Let the
weights be fixed (they do not depend on the outcome), with `w j ≥ 0` for every `j` and
`∑ j, w j ≤ m`, and let `0 ≤ α ≤ 1`. Then every threshold `α * w j / m` lies in `[0, 1]`, and the
union bound gives
`μ (⋃ j ∈ H0, {ω | p j ω ≤ α * w j / m}) ≤ ENNReal.ofReal ((α / m) * ∑ j ∈ H0, w j)`
(`measure_biUnion_le_mul_div_le`), where `(α / m) * ∑ j ∈ H0, w j ≤ α`. So the measure of the
event that the procedure rejects some true null is at most `α`
(`measure_weightedBonferroni_familywiseError_le`). No assumption is made on the joint law of the
p-values. Weights with mean one, `(∑ j, w j) / m = 1`, satisfy `∑ j, w j ≤ m`.

## Main results

* `weightedBonferroniRejections`: the rejection set `{j | x j ≤ α * w j / m}`.
* `weightedBonferroniRejections_spec`: for weights `w j ≥ 0` with mean one, a level
  `0 < α < 1` and valid true-null p-values: the weighted p-value form of the rule when
  `w j > 0`; the threshold `0` of a hypothesis of weight `0`, and the measure `0` of the event
  that such a true null is rejected; the family-wise error bound
  `μ (⋃ j ∈ H0, {ω | p j ω ≤ α * w j / m}) ≤ ENNReal.ofReal ((α / m) * ∑ j ∈ H0, w j)` with
  `(α / m) * ∑ j ∈ H0, w j ≤ α`; and the Bonferroni procedure as the case `w = 1`.

## References

* C. R. Genovese, K. Roeder and L. Wasserman, *False discovery control with p-value weighting*,
  Biometrika 93 (2006), 509–524, §5, Lemma 2. They write the weighted Bonferroni rejection set
  as `{j : P_j / W_j ≤ α / m}` and prove, by this union bound, that it controls the family-wise
  error rate at level `α` in their model, in which the null p-values are uniform and the
  weights have mean one and are independent of the p-values given which nulls are true.
* G. Kichaev, G. Bhatia, P.-R. Loh et al., *Leveraging polygenic functional enrichment to
  improve GWAS power*, Am. J. Hum. Genet. 104 (2019), 65–75, Material and Methods, Eq. 3. They
  normalise the FINDOR bin weights to mean one and apply them through this procedure.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.MultipleTesting

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

/-- **Weighted Bonferroni rejection set.** The hypotheses rejected by the weighted Bonferroni
procedure at level `α` with weights `w`, given observed p-values `x`: those `j` with
`x j ≤ α * w j / m`. The rule is stated through the thresholds `α * w j / m`, so a hypothesis of
weight `w j = 0` has threshold `0`. For `w j > 0` it rejects `j` exactly when the weighted p-value
`x j / w j` is at most `α / m` (`mem_weightedBonferroniRejections_iff_div_le`). With `w = 1` it is
the Bonferroni rejection set `bonferroniRejections α x` (`weightedBonferroniRejections_one`).

Genovese, Roeder and Wasserman (2006), §5, write this set as `{j : P_j / W_j ≤ α / m}`. -/
noncomputable def weightedBonferroniRejections (α : ℝ) (w x : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun j => x j ≤ α * w j / m

@[simp]
theorem mem_weightedBonferroniRejections {α : ℝ} {w x : Fin m → ℝ} {j : Fin m} :
    j ∈ weightedBonferroniRejections α w x ↔ x j ≤ α * w j / m := by
  simp [weightedBonferroniRejections]

-- For a positive weight, the threshold rule is the rule on the weighted p-value `x j / w j`.
theorem mem_weightedBonferroniRejections_iff_div_le {α : ℝ} {w x : Fin m → ℝ} {j : Fin m}
    (hwj : 0 < w j) : j ∈ weightedBonferroniRejections α w x ↔ x j / w j ≤ α / m := by
  rw [mem_weightedBonferroniRejections, div_le_iff₀ hwj, mul_div_right_comm]

-- With unit weights, the weighted Bonferroni procedure is the Bonferroni procedure.
theorem weightedBonferroniRejections_one (α : ℝ) :
    weightedBonferroniRejections α (1 : Fin m → ℝ) = bonferroniRejections α := by
  funext x
  simp [weightedBonferroniRejections, bonferroniRejections]

-- For weights `w j ≥ 0` with `∑ j, w j ≤ m` and for `0 ≤ α`, every `H0` has
-- `(α / m) * ∑ j ∈ H0, w j ≤ α`.
private theorem div_mul_sum_le {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j ≤ m)
    (H0 : Finset (Fin m)) {α : ℝ} (hα₀ : 0 ≤ α) : α / m * ∑ j ∈ H0, w j ≤ α := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hα₀]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc α / m * ∑ j ∈ H0, w j ≤ α / m * m := by
        gcongr
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H0)
          fun j _ _ => hw j).trans hsum
    _ = α := div_mul_cancel₀ α hm'.ne'

-- The union bound for the weighted Bonferroni thresholds: if each `p j` with `j ∈ H0` is a valid
-- p-value under `μ`, `w j ≥ 0` for every `j`, `∑ j, w j ≤ m` and `0 ≤ α ≤ 1`, then
-- `μ (⋃ j ∈ H0, {ω | p j ω ≤ α * w j / m}) ≤ ENNReal.ofReal ((α / m) * ∑ j ∈ H0, w j)`.
theorem measure_biUnion_le_mul_div_le (μ : Measure Ω) (p : Fin m → Ω → ℝ) (H0 : Finset (Fin m))
    (hnull : ∀ j ∈ H0, IsValidPValue μ (p j)) {w : Fin m → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hsum : ∑ j, w j ≤ m) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    μ (⋃ j ∈ H0, {ω | p j ω ≤ α * w j / m}) ≤ ENNReal.ofReal (α / m * ∑ j ∈ H0, w j) := by
  have hset : (⋃ j ∈ H0, {ω | p j ω ≤ α * w j / m}) = {ω | ∃ j ∈ H0, p j ω ≤ α * w j / m} := by
    ext ω
    simp
  have hthr : ∀ j ∈ H0, α * w j / m ∈ Set.Icc (0 : ℝ) 1 := by
    intro j _
    refine ⟨by have := hw j; positivity, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hwj : w j ≤ m :=
      (Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ j)).trans hsum
    rw [div_le_one hm']
    calc α * w j ≤ 1 * m := mul_le_mul hα₁ hwj (hw j) zero_le_one
      _ = m := one_mul _
  rw [hset]
  refine (measure_exists_le_level_le_sum μ H0 p (fun j => α * w j / m) hnull hthr).trans_eq ?_
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

-- The event that the procedure rejects some hypothesis of `H0` is the union of their rejection
-- events.
omit [MeasurableSpace Ω] in
theorem setOf_weightedBonferroniRejections_inter_nonempty (α : ℝ) (w : Fin m → ℝ)
    (p : Fin m → Ω → ℝ) (H0 : Finset (Fin m)) :
    {ω | (weightedBonferroniRejections α w (fun j => p j ω) ∩ H0).Nonempty} =
      ⋃ j ∈ H0, {ω | p j ω ≤ α * w j / m} := by
  ext ω
  simp [Finset.Nonempty, and_comm]

-- If each `p j` with `j ∈ H0` is a valid p-value under `μ`, `w j ≥ 0` for every `j`,
-- `∑ j, w j ≤ m` and `0 ≤ α ≤ 1`, then the weighted Bonferroni procedure rejects some hypothesis
-- of `H0` with measure at most `α`: the event has measure at most `ENNReal.ofReal α`.
theorem measure_weightedBonferroni_familywiseError_le (μ : Measure Ω) (p : Fin m → Ω → ℝ)
    (H0 : Finset (Fin m)) (hnull : ∀ j ∈ H0, IsValidPValue μ (p j)) {w : Fin m → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j ≤ m) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    μ {ω | (weightedBonferroniRejections α w (fun j => p j ω) ∩ H0).Nonempty} ≤
      ENNReal.ofReal α := by
  rw [setOf_weightedBonferroniRejections_inter_nonempty]
  exact (measure_biUnion_le_mul_div_le μ p H0 hnull hw hsum hα₀ hα₁).trans
    (ENNReal.ofReal_le_ofReal (div_mul_sum_le hw hsum H0 hα₀))

/-- **Weighted Bonferroni procedure.** Let `μ` be a measure on `Ω`, let `p : Fin m → Ω → ℝ` be
the p-values of `m` hypotheses, and let `H0 : Finset (Fin m)` be the set of true nulls, each
`p j` with `j ∈ H0` a valid p-value under `μ` (`IsValidPValue μ (p j)`:
`μ {ω | p j ω ≤ u} ≤ ENNReal.ofReal u` for every `u ∈ [0, 1]`). Let `w : Fin m → ℝ` be fixed
weights (they do not depend on `ω`), with `0 ≤ w j` for every `j` and mean one,
`(∑ j, w j) / m = 1`, and let `0 < α < 1`. The procedure rejects `j` when `x j ≤ α * w j / m`,
where `x` is the vector of observed p-values (`weightedBonferroniRejections α w x`). Then:

* **Weighted p-values.** For every `x : Fin m → ℝ` and every `j` with `0 < w j`, `j` is rejected
  exactly when `x j / w j ≤ α / m`.
* **Zero weights.** For every `x` and every `j` with `w j = 0`, `j` is rejected exactly when
  `x j ≤ 0`: its threshold is `0`. For every `j ∈ H0` with `w j = 0`, the event
  `{ω | j ∈ weightedBonferroniRejections α w (fun i => p i ω)}` has measure `0`.
* **Family-wise error.** The event that the procedure rejects some true null,
  `{ω | (weightedBonferroniRejections α w (fun i => p i ω) ∩ H0).Nonempty}`, is
  `⋃ j ∈ H0, {ω | p j ω ≤ α * w j / m}`; its measure is at most
  `ENNReal.ofReal ((α / m) * ∑ j ∈ H0, w j)`, and `(α / m) * ∑ j ∈ H0, w j ≤ α`.
* **Unit weights.** With every weight equal to `1`, the procedure is the Bonferroni procedure:
  `weightedBonferroniRejections α 1 = bonferroniRejections α`.

No assumption is made on the joint law of the p-values.

Sources: Genovese, Roeder and Wasserman (2006), §5, Lemma 2, prove by this union bound that the
procedure controls the family-wise error rate at level `α`, in a model in which the null p-values
are uniform and the weights have mean one and are independent of the p-values given which nulls
are true; Kichaev et al. (2019), Material and Methods, Eq. 3, normalise their weights to mean one
and apply this procedure. -/
theorem weightedBonferroniRejections_spec (μ : Measure Ω) (p : Fin m → Ω → ℝ)
    (H0 : Finset (Fin m)) (hnull : ∀ j ∈ H0, IsValidPValue μ (p j)) (w : Fin m → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hmean : (∑ j, w j) / m = 1) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (∀ (x : Fin m → ℝ) (j : Fin m), 0 < w j →
      (j ∈ weightedBonferroniRejections α w x ↔ x j / w j ≤ α / m)) ∧
    ((∀ (x : Fin m → ℝ) (j : Fin m), w j = 0 →
        (j ∈ weightedBonferroniRejections α w x ↔ x j ≤ 0)) ∧
      ∀ j ∈ H0, w j = 0 → μ {ω | j ∈ weightedBonferroniRejections α w fun i => p i ω} = 0) ∧
    ({ω | (weightedBonferroniRejections α w (fun i => p i ω) ∩ H0).Nonempty} =
        ⋃ j ∈ H0, {ω | p j ω ≤ α * w j / m} ∧
      μ (⋃ j ∈ H0, {ω | p j ω ≤ α * w j / m}) ≤ ENNReal.ofReal (α / m * ∑ j ∈ H0, w j) ∧
      α / m * ∑ j ∈ H0, w j ≤ α) ∧
    weightedBonferroniRejections α (1 : Fin m → ℝ) = bonferroniRejections α := by
  have hm : (m : ℝ) ≠ 0 := by
    rintro h
    rw [h, div_zero] at hmean
    exact zero_ne_one hmean
  have hsum : ∑ j, w j ≤ m := ((div_eq_one_iff_eq hm).1 hmean).le
  refine ⟨fun x j hwj => mem_weightedBonferroniRejections_iff_div_le hwj,
    ⟨fun x j hwj => by simp [hwj], fun j hj hwj => ?_⟩,
    ⟨setOf_weightedBonferroniRejections_inter_nonempty α w p H0,
      measure_biUnion_le_mul_div_le μ p H0 hnull hw hsum hα₀.le hα₁.le,
      div_mul_sum_le hw hsum H0 hα₀.le⟩, weightedBonferroniRejections_one α⟩
  have h := hnull j hj 0 ⟨le_rfl, zero_le_one⟩
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h
  simpa [hwj] using h

end MathlibExt.Probability.Statistics.MultipleTesting
