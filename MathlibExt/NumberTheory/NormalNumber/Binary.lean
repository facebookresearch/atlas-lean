/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.NumberTheory.NormalNumber
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Borel normality in base two

Almost every sequence of independent fair bits has limiting frequency `2⁻ᵏ` for every
binary word of length `k`. In particular, the open unit interval contains a real number
that is normal in base two.

The word-frequency theorem is the binary case of Émile Borel's
*Les probabilités dénombrables et leurs applications arithmétiques* (1909).
The strong-law proof and digit-expansion argument are adapted from the Formal-Math repository's
`FormalizedPapers/NumberTheory/BergelsonDownarowicz2025/NormalProducts/NormalProducts.lean`.
See Vitaly Bergelson and Tomasz Downarowicz,
*On preservation of normality and determinism under arithmetic operations*
([arXiv:2506.12929v1](https://arxiv.org/abs/2506.12929v1)).
-/

namespace MetaMathlibExt.NormalNumber

open Filter MeasureTheory Finset
open scoped Topology ENNReal

private abbrev BinarySequence := ℕ → Fin 2

private noncomputable def binaryFrequency (s : BinarySequence) {k : ℕ}
    (w : Fin k → Fin 2) (n : ℕ) : ℝ :=
  ((Finset.range n).filter (fun i => ∀ j : Fin k, s (i + j) = w j)).card / (n : ℝ)

private def BinaryNormal (s : BinarySequence) : Prop :=
  ∀ k : ℕ, ∀ w : Fin k → Fin 2,
    Tendsto (binaryFrequency s w) atTop (𝓝 ((2 : ℝ)⁻¹ ^ k))

private lemma sum_blocks (f : ℕ → ℝ) (n k : ℕ) :
    (∑ i ∈ range (n * k), f i) = ∑ a ∈ range n, ∑ b ∈ range k, f (a * k + b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private lemma sum_nonneg_bounded (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (a n : ℕ) :
    0 ≤ ∑ i ∈ range n, f (a + i) ∧ (∑ i ∈ range n, f (a + i)) ≤ n := by
  constructor
  · exact sum_nonneg fun i _ => (hf _).1
  · calc
      (∑ i ∈ range n, f (a + i)) ≤ ∑ _i ∈ range n, (1 : ℝ) :=
        sum_le_sum fun i _ => (hf _).2
      _ = n := by simp

private lemma bounded_averages_from_multiples (f : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) {k : ℕ} (hk : 0 < k) {c : ℝ}
    (hc : Tendsto (fun n => (∑ i ∈ range (n * k), f i) / (n * k : ℕ)) atTop (𝓝 c)) :
    Tendsto (fun n => (∑ i ∈ range n, f i) / (n : ℝ)) atTop (𝓝 c) := by
  have hdiv : Tendsto (fun n : ℕ => n / k) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b * k)] with n hn
    exact (Nat.le_div_iff_mul_le hk).2 hn
  have hmul : Tendsto (fun n : ℕ => ((n / k * k : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have hm := tendsto_mod_div_atTop_nhds_zero_nat hk
    have he : (fun n : ℕ => ((n / k * k : ℕ) : ℝ) / n) =ᶠ[atTop]
        fun n : ℕ => 1 - (n % k : ℕ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hnat := Nat.div_add_mod n k
      have hreal : ((n / k * k : ℕ) : ℝ) + (n % k : ℕ) = (n : ℝ) := by
        exact_mod_cast (by simpa [Nat.mul_comm] using hnat)
      apply (eq_sub_iff_add_eq).mpr
      rw [← add_div, hreal, div_self hn0]
    simpa only [sub_zero] using (tendsto_const_nhds.sub hm).congr' he.symm
  have ha : Tendsto (fun n => (∑ i ∈ range (n / k * k), f i) / (n : ℝ)) atTop (𝓝 c) := by
    have h := (hc.comp hdiv).mul hmul
    rw [mul_one] at h
    apply (h.congr' ?_)
    filter_upwards [eventually_ge_atTop k] with n hn
    have hn0 : ((n / k * k : ℕ) : ℝ) ≠ 0 := by
      apply Nat.cast_ne_zero.mpr
      apply Nat.mul_ne_zero
      · exact ne_of_gt ((Nat.le_div_iff_mul_le hk).2 (by simpa using hn) : 0 < n / k)
      · omega
    simp only [Function.comp_apply, div_mul_div_cancel₀ hn0]
  have hrem : Tendsto (fun n => (∑ i ∈ range (n % k), f (n / k * k + i)) / (n : ℝ))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_mod_div_atTop_nhds_zero_nat hk)
    · intro n
      exact div_nonneg (sum_nonneg_bounded f hf _ _).1 (Nat.cast_nonneg _)
    · intro n
      exact div_le_div_of_nonneg_right (sum_nonneg_bounded f hf _ _).2 (Nat.cast_nonneg _)
  have h := ha.add hrem
  convert h using 1
  · funext n
    rw [← add_div, ← sum_range_add]
    rw [Nat.mul_comm (n / k) k, Nat.div_add_mod]
  · simp

local instance fairCoin_probability :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) := by
  constructor
  norm_num [Measure.uniformOfFinset, Measure.sum_apply]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private noncomputable def fairBits : Measure BinarySequence :=
  Measure.infinitePi (fun _ : ℕ => Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)))

local instance fairBits_probability : IsProbabilityMeasure fairBits := by
  unfold fairBits
  infer_instance

private noncomputable def blockIndicator {k : ℕ} (w : Fin k → Fin 2)
    (i : ℕ) (s : BinarySequence) : ℝ := if (fun j : Fin k => s (i + j)) = w then 1 else 0

private lemma blockIndicator_measurable {k : ℕ} (w : Fin k → Fin 2) (i : ℕ) :
    Measurable (blockIndicator w i) := by
  unfold blockIndicator
  exact Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const)
    measurable_const measurable_const

private lemma block_tuple_law {k : ℕ} (i : ℕ) :
    fairBits.map (fun s (j : Fin k) => s (i + j)) =
      Measure.pi (fun _ : Fin k => Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) := by
  unfold fairBits
  rw [Measure.map_infinitePi_infinitePi_of_inj (by
    intro a b h
    apply Fin.ext
    change i + a.val = i + b.val at h
    omega), Measure.infinitePi_eq_pi]

private lemma blockIndicator_integral {k : ℕ} (w : Fin k → Fin 2) (i : ℕ) :
    (∫ s, blockIndicator w i s ∂fairBits) = (2 : ℝ)⁻¹ ^ k := by
  let g : (Fin k → Fin 2) → ℝ := fun t => if t = w then 1 else 0
  have hg : Measurable g := measurable_of_countable g
  have he : blockIndicator w i = g ∘ (fun s (j : Fin k) => s (i + j)) := rfl
  rw [he]
  simp only [Function.comp_apply]
  rw [← integral_map (by exact Measurable.aemeasurable (by fun_prop)) hg.aestronglyMeasurable,
    block_tuple_law]
  have hg' : g = Set.indicator {w} (fun _ => (1 : ℝ)) := by
    funext t
    simp [g, Set.indicator]
  rw [hg', integral_indicator (measurableSet_singleton w)]
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_def]
  have hb (b : Fin 2) : Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)) {b} = (2 : ℝ≥0∞)⁻¹ := by
    simp
  simp [hb, ENNReal.toReal_pow]

private lemma blockIndicator_identDistrib {k : ℕ} (w : Fin k → Fin 2) (i j : ℕ) :
    ProbabilityTheory.IdentDistrib (blockIndicator w i) (blockIndicator w j) fairBits fairBits := by
  have h : ProbabilityTheory.IdentDistrib
      (fun s (a : Fin k) => s (i + a)) (fun s (a : Fin k) => s (j + a)) fairBits fairBits := by
    refine ⟨(by exact Measurable.aemeasurable (by fun_prop)),
      (by exact Measurable.aemeasurable (by fun_prop)), ?_⟩
    rw [block_tuple_law, block_tuple_law]
  exact h.comp (measurable_of_countable (fun t : Fin k → Fin 2 => if t = w then (1 : ℝ) else 0))

private lemma blockIndicator_indep {k : ℕ} (w : Fin k → Fin 2) (r a b : ℕ) (hab : a ≠ b) :
    ProbabilityTheory.IndepFun (blockIndicator w (a * k + r))
      (blockIndicator w (b * k + r)) fairBits := by
  classical
  let S := Finset.Ico (a * k + r) (a * k + r + k)
  let T := Finset.Ico (b * k + r) (b * k + r + k)
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    simp only [S, T, Finset.mem_Ico] at hn hm
    have h : a < b ∨ b < a := lt_or_gt_of_ne hab
    rcases h with h | h
    · have := Nat.mul_le_mul_right k (Nat.succ_le_iff.mpr h)
      rw [Nat.succ_mul] at this
      omega
    · have := Nat.mul_le_mul_right k (Nat.succ_le_iff.mpr h)
      rw [Nat.succ_mul] at this
      omega
  have hind : ProbabilityTheory.iIndepFun (fun i (s : BinarySequence) => s i) fairBits := by
    exact ProbabilityTheory.iIndepFun_infinitePi (fun _ => measurable_id)
  have h := hind.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  let eS : Fin k → S := fun j => ⟨a * k + r + j, by simp [S]⟩
  let eT : Fin k → T := fun j => ⟨b * k + r + j, by simp [T]⟩
  exact h.comp (measurable_of_countable (fun z : S → Fin 2 =>
    if (fun j => z (eS j)) = w then (1 : ℝ) else 0))
    (measurable_of_countable (fun z : T → Fin 2 =>
    if (fun j => z (eT j)) = w then (1 : ℝ) else 0))

private lemma normal_fairBits : ∀ᵐ s ∂fairBits, BinaryNormal s := by
  classical
  apply ae_all_iff.mpr
  intro k
  apply ae_all_iff.mpr
  intro w
  by_cases hk : k = 0
  · subst k
    have he (s : BinarySequence) (n : ℕ) : binaryFrequency s w n = (n : ℝ) / n := by
      simp [binaryFrequency]
    filter_upwards [] with s
    change Tendsto (binaryFrequency s w) atTop (𝓝 ((2 : ℝ)⁻¹ ^ 0))
    simp only [show binaryFrequency s w = (fun n : ℕ => (n : ℝ) / n) from funext (he s), pow_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact (div_self hn0).symm
  -- Starts in one residue class modulo k give disjoint blocks.
  have hstrong (r : Fin k) : ∀ᵐ s ∂fairBits,
      Tendsto (fun n => (∑ a ∈ range n, blockIndicator w (a * k + r) s) / (n : ℝ))
        atTop (𝓝 ((2 : ℝ)⁻¹ ^ k)) := by
    have hint : Integrable (blockIndicator w (0 * k + r)) fairBits := by
      apply Integrable.mono' (integrable_const (1 : ℝ))
        (blockIndicator_measurable w _).aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun s => by simp [blockIndicator]; split <;> norm_num)
    have h := ProbabilityTheory.strong_law_ae_real
      (fun a => blockIndicator w (a * k + r)) hint
      (fun a b hab => blockIndicator_indep w r a b hab)
      (fun a => blockIndicator_identDistrib w _ _)
    simpa [blockIndicator_integral] using h
  filter_upwards [ae_all_iff.mpr hstrong] with s hs
  -- Average the residue-class limits, then account for the last partial block.
  have hsum := tendsto_finsetSum Finset.univ (fun r _ => hs r)
  have hm : Tendsto (fun n => (∑ i ∈ range (n * k), blockIndicator w i s) / (n * k : ℕ))
      atTop (𝓝 ((2 : ℝ)⁻¹ ^ k)) := by
    have h := hsum.div_const (k : ℝ)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have hlast : (∑ _r : Fin k, (2 : ℝ)⁻¹ ^ k) / (k : ℝ) = (2 : ℝ)⁻¹ ^ k := by
      simp [hk0]
    rw [hlast] at h
    convert h using 1
    funext n
    rw [sum_blocks, Nat.cast_mul, div_mul_eq_div_div, ← sum_div]
    congr 1
    rw [sum_comm]
    congr 1
    exact (Fin.sum_univ_eq_sum_range
      (fun b => ∑ a ∈ range n, blockIndicator w (a * k + b) s) k).symm
  have h := bounded_averages_from_multiples (fun i => blockIndicator w i s)
    (fun i => by simp [blockIndicator]; split <;> norm_num) (Nat.pos_of_ne_zero hk) hm
  convert h using 1
  funext n
  unfold binaryFrequency blockIndicator
  simp only [funext_iff]
  rw [Finset.sum_boole]

/-- Under the fair-coin product measure, almost every binary sequence has limiting frequency
`1 / 2 ^ k` for every word of length `k`. Count all starts in `Finset.range n`, including
overlapping occurrences and words that extend past the prefix. -/
public theorem ae_tendsto_binaryWordFrequency :
    ∀ᵐ s : ℕ → Fin 2 ∂Measure.infinitePi
        (fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))),
      ∀ (k : ℕ) (w : Fin k → Fin 2),
        Tendsto (fun n : ℕ ↦
          (((Finset.range n).filter (fun i ↦ ∀ j : Fin k, s (i + j) = w j)).card : ℝ) / n)
          atTop (𝓝 (1 / (2 : ℝ) ^ k)) := by
  change ∀ᵐ s ∂fairBits, _
  filter_upwards [normal_fairBits] with s hs k w
  have h := hs k w
  unfold binaryFrequency at h
  simpa only [inv_pow, one_div] using h

private lemma real_ofDigits_head (s : BinarySequence) :
    2 * Real.ofDigits s = (s 0 : ℝ) + Real.ofDigits (fun n => s (n + 1)) := by
  rw [Real.ofDigits_eq_sum_add_ofDigits s 1]
  simp only [sum_range_one, Real.ofDigitsTerm, zero_add, pow_one, Nat.cast_ofNat]
  ring

private lemma ofDigits_lt_one_of_zero (s : BinarySequence) {n : ℕ} (hn : s n = 0) :
    Real.ofDigits s < 1 := by
  have hg : Real.ofDigits (fun _ => (1 : Fin 2)) = 1 := by
    exact Real.ofDigits_const_last_eq_one 1
  rw [← hg, Real.ofDigits, Real.ofDigits]
  apply Summable.tsum_lt_tsum (i := n)
  · intro j
    unfold Real.ofDigitsTerm
    gcongr
    have := (s j).isLt
    exact_mod_cast (by omega : (s j).val ≤ 1)
  · simp [Real.ofDigitsTerm, hn]
  · exact Real.summable_ofDigitsTerm
  · exact Real.summable_ofDigitsTerm

private lemma ofDigits_prefix_integer (s : BinarySequence) (n : ℕ) :
    ∃ a : ℕ, (2 : ℝ) ^ n * Real.ofDigits s =
      a + Real.ofDigits (fun i => s (i + n)) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨2 * a + (s n).val, ?_⟩
    rw [pow_succ', mul_assoc, ha, mul_add,
      real_ofDigits_head (fun i => s (i + n))]
    push_cast
    simp only [zero_add]
    rw [← add_assoc]
    congr 1
    congr 1
    funext i
    congr 1
    omega

private lemma digitSeq_two_ofDigits (s : BinarySequence)
    (hs : ∀ n, ∃ j, n ≤ j ∧ s j = 0) (n : ℕ) :
    digitSeq 2 (Real.ofDigits s) n = (s n).val := by
  -- A zero in every tail rules out an expansion ending in ones.
  have htail (m : ℕ) : Real.ofDigits (fun i => s (i + m)) < 1 := by
    obtain ⟨j, hj, hz⟩ := hs m
    apply ofDigits_lt_one_of_zero _ (n := j - m)
    simpa [Nat.sub_add_cancel hj] using hz
  have hx : Real.ofDigits s ∈ Set.Ico (0 : ℝ) 1 := by
    exact ⟨Real.ofDigits_nonneg _, by simpa using htail 0⟩
  obtain ⟨a, ha⟩ := ofDigits_prefix_integer s n
  have hscaled : (2 : ℝ) ^ (n + 1) * Real.ofDigits s =
      Real.ofDigits (fun i => s (i + (n + 1))) + ((2 * a + (s n).val : ℕ) : ℝ) := by
    rw [pow_succ', mul_assoc, ha, mul_add, real_ofDigits_head (fun i => s (i + n))]
    push_cast
    simp only [zero_add, ← Nat.add_assoc, Nat.add_comm n 1]
    ring
  rw [digitSeq, Nat.cast_ofNat, Int.fract_eq_self.mpr hx, hscaled,
    Nat.floor_add_natCast (Real.ofDigits_nonneg _), Nat.floor_eq_zero.mpr (htail _), zero_add]
  have := (s n).isLt
  omega

private lemma normal_has_digit (s : BinarySequence) (hs : BinaryNormal s) (d : Fin 2) :
    ∀ n, ∃ j, n ≤ j ∧ s j = d := by
  intro n
  by_contra! h
  have hlim := hs 1 (fun _ => d)
  have hzero : Tendsto (fun N => binaryFrequency s (fun _ : Fin 1 => d) N) atTop (𝓝 0) := by
    have hbound (N : ℕ) : 0 ≤ binaryFrequency s (fun _ : Fin 1 => d) N ∧
        binaryFrequency s (fun _ : Fin 1 => d) N ≤ (n : ℝ) / N := by
      unfold binaryFrequency
      constructor
      · positivity
      · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Nat.cast_le.mpr
        apply (card_le_card ?_).trans_eq (card_range n)
        intro j hj
        have hz := (mem_filter.mp hj).2 (0 : Fin 1)
        simp only [Fin.val_zero, Nat.add_zero] at hz
        exact mem_range.mpr (by by_contra! hn; exact h j hn hz)
    have hh : Tendsto (fun N : ℕ => (n : ℝ) / N) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_nhds_zero_nat.const_mul (n : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun N => (hbound N).1) (fun N => (hbound N).2)
  have hh := tendsto_nhds_unique hlim hzero
  norm_num at hh

/-- There is a base-two normal real number strictly between zero and one. -/
public theorem exists_isNormalInBase_two : ∃ x ∈ Set.Ioo (0 : ℝ) 1, IsNormalInBase 2 x := by
  obtain ⟨s, hs⟩ := normal_fairBits.exists
  obtain ⟨i, -, hi⟩ := normal_has_digit s hs 1 0
  obtain ⟨j, -, hj⟩ := normal_has_digit s hs 0 0
  have hpos : 0 < Real.ofDigitsTerm s i := by
    simp [Real.ofDigitsTerm, hi]
  refine ⟨Real.ofDigits s,
    ⟨hpos.trans_le (Real.summable_ofDigitsTerm.le_tsum i (fun _ _ => Real.ofDigitsTerm_nonneg)),
      ofDigits_lt_one_of_zero s hj⟩, ?_⟩
  intro k w hw
  have h := hs k (fun j => (⟨w j, hw j⟩ : Fin 2))
  unfold binaryFrequency at h
  simpa [digitSeq_two_ofDigits s (normal_has_digit s hs 0),
    Fin.ext_iff, inv_pow, one_div] using h

end MetaMathlibExt.NormalNumber
