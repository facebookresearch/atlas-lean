/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.SizeDependentSplitting
public import Mathlib.Analysis.Normed.Field.Instances

/-!
# Tests for population-size-dependent binary splitting

Every definition is evaluated directly on concrete arrays.

* `successes` and `process` run on the deterministic array `U n j = (j + 1) / (n + 2)` on
  `Unit`, with a splitting probability that depends on the population size, so that the tests
  separate `≤` from `<`, the current row from row `0`, and `p (Z n)` from `p z₀`.
* `IsUniformArray` holds for the coordinates of a product of uniform laws, fails for a constant
  array (wrong law) and fails for an array repeating one uniform coordinate (no independence).
* `linearLimit` is `3` when all of three individuals split with `v = 1` (with every variable
  `0`, and with every variable `1` on the boundary `1 ≤ 1`) or none splits with `v = 0`, and
  `0`, not `3`, when none splits with `v = 1/3`.
* `linearLimit_pos_and_atomless` applies to the coordinate array: for `v = 1/2` the limit is
  almost surely positive and atomless, for `v = 1` it is almost surely positive, and for `v = 1`
  its law is the point mass at `3`, so the atomless part needs `v < 1`.
-/

@[expose] public section

namespace MathlibExtTest.Probability.BranchingProcess.SizeDependentSplitting

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Probability.SizeDependentSplitting

/-- The deterministic test array `U n j = (j + 1) / (n + 2)` on `Unit`. -/
noncomputable def testArray : ℕ → ℕ → Unit → ℝ := fun n j _ => ((j : ℝ) + 1) / ((n : ℝ) + 2)

/-- The size-dependent test probability `p z = 1 / (z + 1)`. -/
noncomputable def testProb : ℕ → ℝ := fun z => 1 / ((z : ℝ) + 1)

private lemma successes_eq_sum (p : ℕ → ℝ) (U : ℕ → ℕ → Unit → ℝ) (n z : ℕ) :
    successes p U n z () = ∑ j ∈ Finset.range z, if U n j () ≤ p z then 1 else 0 := by
  unfold successes
  rw [Finset.card_filter]

/-- Row `0` is `1/2, 1, 3/2`: with `p = 1/2` only `j = 0` splits (on the boundary). -/
theorem successes_row_zero : successes (fun _ => 1 / 2) testArray 0 3 () = 1 := by
  rw [successes_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, testArray]
  norm_num

/-- The boundary case counts: a strict inequality would give `0`. -/
theorem successes_row_zero_ne : successes (fun _ => 1 / 2) testArray 0 3 () ≠ 0 := by
  rw [successes_row_zero]
  norm_num

/-- Row `1` is `1/3, 2/3, 1`: with `p = 2/3` two of three split; row `0` would give one. -/
theorem successes_row_one : successes (fun _ => 2 / 3) testArray 1 3 () = 2 := by
  rw [successes_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, testArray]
  norm_num

/-- The probability is read at the population size: `p z = z / 4` at `z = 2` lets `j = 0`
split, while `p 0 = 0` would not. -/
theorem successes_size_dependent :
    successes (fun z => (z : ℝ) / 4) testArray 0 2 () = 1 := by
  rw [successes_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, testArray]
  norm_num

theorem process_one : process testProb testArray 1 1 () = 2 := by
  have h : process testProb testArray 1 1 () = 1 + successes testProb testArray 0 1 () := rfl
  rw [h, successes_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, testArray, testProb]
  norm_num

theorem process_two : process testProb testArray 1 2 () = 3 := by
  have h : process testProb testArray 1 2 () =
      process testProb testArray 1 1 () +
        successes testProb testArray 1 (process testProb testArray 1 1 ()) () := rfl
  rw [h, process_one, successes_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, testArray, testProb]
  norm_num

/-- The process from one individual is `1, 2, 3, 4`. Reading `p z₀` at every cycle gives `5`
at cycle `3`, reading row `0` at every cycle gives `2` at cycle `2`, and a strict inequality
gives `1` at cycle `1`. -/
theorem process_three : process testProb testArray 1 3 () = 4 := by
  have h : process testProb testArray 1 3 () =
      process testProb testArray 1 2 () +
        successes testProb testArray 2 (process testProb testArray 1 2 ()) () := rfl
  rw [h, process_two, successes_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, testArray, testProb]
  norm_num

theorem process_three_ne : process testProb testArray 1 3 () ≠ 5 := by
  rw [process_three]
  norm_num

theorem process_zero_start : process testProb testArray 7 0 () = 7 := rfl

/-- The uniform law on `[0, 1]`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- The coordinates of the product of uniform laws form a uniform array. -/
theorem isUniformArray_coordinates :
    IsUniformArray (fun n j (ω : ℕ × ℕ → ℝ) => ω (n, j))
      (Measure.infinitePi fun _ : ℕ × ℕ => unif) where
  measurable _ _ := measurable_pi_apply _
  indep := iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  map_eq n j := Measure.infinitePi_map_eval _ (n, j)

private lemma unif_Iic_half : unif (Iic (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  rw [unif, Measure.restrict_apply measurableSet_Iic]
  have : Iic (1 / 2 : ℝ) ∩ Icc 0 1 = Icc 0 (1 / 2) := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, by linarith⟩
  rw [this, Real.volume_Icc, sub_zero]

/-- A constant array is not uniform: its law is a point mass. -/
theorem not_isUniformArray_const :
    ¬ IsUniformArray (fun _ _ (_ : Unit) => (1 / 2 : ℝ)) (Measure.dirac ()) := by
  intro h
  have h1 := congrArg (fun ν : Measure ℝ => ν {1 / 2}) (h.map_eq 0 0)
  simp only [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply_of_mem
    (mem_singleton (1 / 2 : ℝ)), Measure.restrict_apply (measurableSet_singleton _)] at h1
  exact one_ne_zero (h1.trans (measure_mono_null inter_subset_left Real.volume_singleton))

/-- An array repeating one uniform coordinate has uniform entries but is not independent:
`P(U ≤ 1/2, U ≤ 1/2) = 1/2 ≠ 1/4`. -/
theorem not_isUniformArray_repeated :
    ¬ IsUniformArray (fun _ _ (ω : ℕ × ℕ → ℝ) => ω (0, 0))
      (Measure.infinitePi fun _ : ℕ × ℕ => unif) := by
  intro h
  have hind := h.indep.indepFun (i := (0, 0)) (j := (0, 1)) (by simp)
  have hmul := hind.measure_inter_preimage_eq_mul (Iic (1 / 2)) (Iic (1 / 2))
    measurableSet_Iic measurableSet_Iic
  simp only [inter_self] at hmul
  have hval : (Measure.infinitePi fun _ : ℕ × ℕ => unif)
      ((fun ω : ℕ × ℕ → ℝ => ω (0, 0)) ⁻¹' Iic (1 / 2)) = ENNReal.ofReal (1 / 2) := by
    rw [← Measure.map_apply (measurable_pi_apply _) measurableSet_Iic,
      Measure.infinitePi_map_eval _ (0, 0), unif_Iic_half]
  rw [hval, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at hmul
  norm_num at hmul

private lemma process_all_split (z₀ n : ℕ) :
    process (fun _ => (1 : ℝ)) (fun _ _ (_ : Unit) => (0 : ℝ)) z₀ n () = 2 ^ n * z₀ := by
  induction n with
  | zero => simp [process]
  | succ n ih =>
    simp only [process, successes]
    rw [Finset.filter_true_of_mem fun j _ => zero_le_one, Finset.card_range, ih]
    ring

private lemma process_all_split_at_one (z₀ n : ℕ) :
    process (fun _ => (1 : ℝ)) (fun _ _ (_ : Unit) => (1 : ℝ)) z₀ n () = 2 ^ n * z₀ := by
  induction n with
  | zero => simp [process]
  | succ n ih =>
    simp only [process, successes]
    rw [Finset.filter_true_of_mem fun j _ => le_rfl, Finset.card_range, ih]
    ring

private lemma process_none_split {v : ℝ} (hv : v < 1) (z₀ n : ℕ) :
    process (fun _ => v) (fun _ _ (_ : Unit) => (1 : ℝ)) z₀ n () = z₀ := by
  induction n with
  | zero => simp [process]
  | succ n ih =>
    simp only [process, successes]
    rw [Finset.filter_false_of_mem fun j _ => not_le.2 hv, Finset.card_empty, ih, Nat.add_zero]

/-- With `v = 1` and every variable `0`, three individuals double each cycle and the
normalized limit is `3`. -/
theorem linearLimit_all_split :
    linearLimit 1 (fun _ _ (_ : Unit) => (0 : ℝ)) 3 () = 3 := by
  unfold linearLimit
  have : (fun n => (process (fun _ => (1 : ℝ)) (fun _ _ (_ : Unit) => (0 : ℝ)) 3 n () : ℝ) /
      (1 + 1) ^ n) = fun _ => (3 : ℝ) := by
    funext n
    rw [process_all_split]
    push_cast
    field_simp
    ring
  rw [this]
  exact tendsto_const_nhds.limUnder_eq

/-- With `v = 1` and every variable `1`, every individual splits (`1 ≤ 1`) and the normalized
limit is `3`; the probability `v / 2` would let nobody split and give `0`. -/
theorem linearLimit_all_split_at_one :
    linearLimit 1 (fun _ _ (_ : Unit) => (1 : ℝ)) 3 () = 3 := by
  unfold linearLimit
  have : (fun n => (process (fun _ => (1 : ℝ)) (fun _ _ (_ : Unit) => (1 : ℝ)) 3 n () : ℝ) /
      (1 + 1) ^ n) = fun _ => (3 : ℝ) := by
    funext n
    rw [process_all_split_at_one]
    push_cast
    field_simp
    ring
  rw [this]
  exact tendsto_const_nhds.limUnder_eq

/-- With `v = 0` and every variable `1`, nobody splits and the normalization is by `1 ^ n`. -/
theorem linearLimit_none_split_zero :
    linearLimit 0 (fun _ _ (_ : Unit) => (1 : ℝ)) 3 () = 3 := by
  unfold linearLimit
  have : (fun n => (process (fun _ => (0 : ℝ)) (fun _ _ (_ : Unit) => (1 : ℝ)) 3 n () : ℝ) /
      (1 + 0) ^ n) = fun _ => (3 : ℝ) := by
    funext n
    rw [process_none_split (by norm_num)]
    simp
  rw [this]
  exact tendsto_const_nhds.limUnder_eq

/-- With `v = 1/3` and every variable `1`, nobody splits and `3 / (4/3) ^ n → 0`. -/
theorem linearLimit_none_split :
    linearLimit (1 / 3) (fun _ _ (_ : Unit) => (1 : ℝ)) 3 () = 0 := by
  unfold linearLimit
  have : (fun n => (process (fun _ => (1 / 3 : ℝ)) (fun _ _ (_ : Unit) => (1 : ℝ)) 3 n () : ℝ) /
      (1 + 1 / 3) ^ n) = fun n => 3 * (3 / 4 : ℝ) ^ n := by
    funext n
    rw [process_none_split (by norm_num),
      show (1 + 1 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num, inv_pow, div_inv_eq_mul]
    push_cast
    ring
  rw [this]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num)).const_mul 3
  rw [mul_zero] at h
  exact h.limUnder_eq

theorem linearLimit_none_split_ne :
    linearLimit (1 / 3) (fun _ _ (_ : Unit) => (1 : ℝ)) 3 () ≠ 3 := by
  rw [linearLimit_none_split]
  norm_num

/-- For `v = 1/2` the limit from three individuals of the coordinate array is almost surely
positive and its law has no atoms. -/
theorem linearLimit_coordinates_half :
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ × ℕ => unif),
        0 < linearLimit (1 / 2) (fun n j (ω : ℕ × ℕ → ℝ) => ω (n, j)) 3 ω) ∧
      ∀ x : ℝ, (Measure.infinitePi fun _ : ℕ × ℕ => unif)
        {ω | linearLimit (1 / 2) (fun n j (ω : ℕ × ℕ → ℝ) => ω (n, j)) 3 ω = x} = 0 := by
  obtain ⟨hpos, hatoms⟩ :=
    WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted.linearLimit_pos_and_atomless
      isUniformArray_coordinates (v := 1 / 2) (z₀ := 3) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hpos, hatoms (by norm_num)⟩

/-- For `v = 1` the limit is still almost surely positive. -/
theorem linearLimit_coordinates_one_pos :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ × ℕ => unif),
      0 < linearLimit 1 (fun n j (ω : ℕ × ℕ → ℝ) => ω (n, j)) 3 ω :=
  (WantedExt.Probability.BranchingProcess.SizeDependentSplittingWanted.linearLimit_pos_and_atomless
    isUniformArray_coordinates (v := 1) (z₀ := 3) (by norm_num) le_rfl (by norm_num)).1

/-- For `v = 1` the law of the limit is the point mass at `3`, so the hypothesis `v < 1` of the
atomless part cannot be dropped. -/
theorem linearLimit_coordinates_one_atom :
    (Measure.infinitePi fun _ : ℕ × ℕ => unif)
      {ω | linearLimit 1 (fun n j (ω : ℕ × ℕ → ℝ) => ω (n, j)) 3 ω = 3} = 1 := by
  have h := linearLimit_ae_eq_of_one isUniformArray_coordinates 3
  rw [measure_congr (ae_eq_univ.mpr ?_), measure_univ]
  rw [ae_iff] at h
  simpa [Set.compl_ofPred] using h

end MathlibExtTest.Probability.BranchingProcess.SizeDependentSplitting
