/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.InfinitePi

/-!
# Relative age in null recurrent renewal processes (Thorisson, Problem 1.1)

H. Thorisson asked whether the relative age `U_t = A_t / D_t` of a null recurrent renewal process
(i.i.d. strictly positive non-lattice recurrence times with infinite mean) still tends in
distribution to the uniform law on `[0, 1]`, as it does in the positive recurrent case. This module
proves `nullRecurrentRelativeAgeUniform_refuted`: it need not.

The proof is an explicit elementary witness; it does not prove the stronger limit theorem of
Blanchet, Glynn and Thorisson and of Angus and Ding for regularly varying tails, which the theorem's
docstring cites as the resolution. The recurrence times are i.i.d., equal to `ℓ j` with probability
`2^{-(j+1)}` for `j ∈ ℕ`, where `ℓ 0 = 1`, `ℓ 1 = √2` and `ℓ j = 8^{j²}` for `j ≥ 2` (`len` below);
they are the coordinates `ω ↦ ℓ (ω i)` of the product of geometric laws (Mathlib's
`geometricMeasure` and `Measure.infinitePi`). The atoms at `1` and `√2` rule out every lattice `dℤ`,
and the atom at `ℓ j` alone contributes `8^{j²} 2^{-(j+1)}` to the mean, which is therefore
infinite. For `n ∈ ℕ` let `M = 2^{n+5}` and `t = M ℓ(n + 2)`, so that `ℓ(n + 3) > 2 t`. With
probability at least `1 - (1 - 2^{-(n+4)})^M ≥ 1 - e^{-2} ≥ 2/3`, one of the first `M` indices is at
least `n + 3`. Before the first such index every cycle has length at most `ℓ(n + 2)`, so that cycle
starts by time `t` and is longer than `2 t`: it covers `t` with relative age at most `1/2`. So
`P(U_t ≤ 1/2) ≥ 2/3` along times `t → ∞`, while the uniform law would give `1/2`.

## References

* H. Thorisson, Some Open Probability Problems, Problem 1.1.
* J. Angus and Y. Ding, On the ratio of current age to total life for null recurrent renewal
  processes, Statist. Probab. Lett. (2020),
  https://www.sciencedirect.com/science/article/pii/S0167715220300481.
* J. Blanchet, P. Glynn and H. Thorisson, On the limiting ratio of current age to total life for
  null recurrent renewal processes, arXiv:1503.08374.
-/

@[expose] public section

namespace MathlibExt.Probability.NullRecurrentRenewalRelativeAgeAMR98Problem0001Wanted

/-!
Source: H. Thorisson, Some Open Probability Problems, Problem 1.1. UnsolvedMath record UM-09900001
(`AMR-098-0001`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The claim refuted is the universal one, for zero-delay processes (`S_0 = 0`), a special case of
Thorisson's setting, so its failure answers the question. `X 0, X 1, …` are i.i.d. (Mathlib
`iIndepFun` plus `IdentDistrib`), strictly positive, non-lattice (`P(X ∈ dℤ) < 1` for every `d > 0`,
Thorisson's definition) with `E X = ∞`. With `S n = X 0 + ⋯ + X (n - 1)`, the event `{U_t ≤ u}` is
that `t` lies in a cycle `[S n, S (n + 1))` (of length `X n = D_t`) with `t - S n = A_t ≤ u X n`.
Convergence in distribution to the uniform law is `P(U_t ≤ u) → u` for every `u ∈ [0, 1]` (the
uniform distribution function is continuous).
-/

/-- The partial sums `S n = X 0 + ⋯ + X (n - 1)` (`S 0 = 0`) of arbitrary real increments `X i`.
They are the renewal epochs of a zero-delay renewal process when the `X i` are independent,
identically distributed, positive recurrence times. -/
def renewalEpoch {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, X i ω

/-- The existential test: some `n` has `S n ≤ t < S (n + 1)` and `t - S n ≤ u * X n`. When the
increments are positive the intervals `[S n, S (n + 1))` are disjoint, so at most one `n` covers
`t`; when one does, this is the event `{U_t ≤ u}` that the relative age
`A_t / D_t = (t - S n) / X n` of the cycle of length `X n` containing `t` is at most `u`. -/
def relativeAgeLE {Ω : Type*} (X : ℕ → Ω → ℝ) (t u : ℝ) : Set Ω :=
  {ω | ∃ n, renewalEpoch X n ω ≤ t ∧ t < renewalEpoch X (n + 1) ω ∧
    t - renewalEpoch X n ω ≤ u * X n ω}

/-- Thorisson's Problem 1.1 (Some Open Probability Problems): for every null recurrent renewal
process (i.i.d. strictly positive non-lattice recurrence times with infinite mean), the relative
age `U_t = A_t / D_t` tends in distribution to the uniform law on `[0, 1]`, i.e.
`P(U_t ≤ u) → u` for every `u ∈ [0, 1]`. -/
def nullRecurrentRelativeAgeUniform : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : ℕ → Ω → ℝ), (∀ i, Measurable (X i)) →
    ProbabilityTheory.iIndepFun X P →
    (∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) P P) → (∀ i ω, 0 < X i ω) →
    (∀ d : ℝ, 0 < d → P {ω | ∃ k : ℤ, X 0 ω = k * d} < 1) →
    ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂P = ⊤ →
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun t : ℝ => P (relativeAgeLE X t u)) Filter.atTop (nhds (ENNReal.ofReal u))

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ### The witness

The recurrence times take the value `len j` with probability `2^{-(j+1)}`: coordinate `i` of a
sample `ω : ℕ → ℕ` of the product of geometric laws `geometricMeasure (1/2)` is the index of the
`i`-th recurrence time `len (ω i)`. -/

/-- The success probability `1/2` of the geometric laws. -/
private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The recurrence-time values: `len 0 = 1`, `len 1 = √2` and `len j = 8 ^ (j * j)` for `j ≥ 2`. -/
private noncomputable def len (j : ℕ) : ℝ := if j = 1 then √2 else 8 ^ (j * j)

-- The law of the witness's sample of indices.
local notation "𝐏" => Measure.infinitePi (fun _ : ℕ => geometricMeasure half)

private lemma half_ne_zero : half ≠ 0 := by
  intro h
  have h' := congrArg Subtype.val h
  norm_num [half] at h'

private lemma geometricMeasure_half_singleton (j : ℕ) :
    geometricMeasure half {j} = ENNReal.ofReal ((1 / 2) ^ (j + 1)) := by
  rw [geometricMeasure_singleton half_ne_zero]
  congr 1
  change (1 - 1 / 2 : ℝ) ^ j * (1 / 2) = (1 / 2) ^ (j + 1)
  ring

private lemma len_pos (j : ℕ) : 0 < len j := by
  unfold len
  split_ifs <;> positivity

private lemma len_zero : len 0 = 1 := by
  simp [len]

private lemma len_one : len 1 = √2 := by
  simp [len]

private lemma len_of_ne_one {j : ℕ} (hj : j ≠ 1) : len j = 8 ^ (j * j) := by
  simp [len, hj]

private lemma len_le (j : ℕ) : len j ≤ 8 ^ (j * j) := by
  by_cases hj : j = 1
  · subst hj
    rw [len_one]
    norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  · exact (len_of_ne_one hj).le

private lemma len_mono {i m : ℕ} (him : i ≤ m) (hm : m ≠ 1) : len i ≤ len m := by
  rw [len_of_ne_one hm]
  exact (len_le i).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul him him))

/-- Two atoms with irrational ratio: no lattice `dℤ` carries the law of `len (ω 0)`. -/
private lemma prob_lattice_lt_one (d : ℝ) :
    𝐏 {ω : ℕ → ℕ | ∃ k : ℤ, len (ω 0) = k * d} < 1 := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ∀ k : ℤ, len j ≠ k * d := by
    by_contra hcon
    push Not at hcon
    obtain ⟨k₁, hk₁⟩ := hcon 0
    obtain ⟨k₂, hk₂⟩ := hcon 1
    rw [len_zero] at hk₁
    rw [len_one] at hk₂
    have hk₁0 : (k₁ : ℝ) ≠ 0 := by
      rintro h0
      rw [h0, zero_mul] at hk₁
      exact one_ne_zero hk₁
    refine irrational_sqrt_two.ne_rational k₂ k₁ ?_
    rw [eq_div_iff hk₁0]
    calc √2 * k₁ = k₂ * (k₁ * d) := by rw [hk₂]; ring
      _ = k₂ := by rw [← hk₁, mul_one]
  have hsub : {ω : ℕ → ℕ | ∃ k : ℤ, len (ω 0) = k * d} ⊆ (fun ω : ℕ → ℕ => ω 0) ⁻¹' {j}ᶜ := by
    rintro ω ⟨k, hk⟩ hω
    have hω' : ω 0 = j := hω
    rw [hω'] at hk
    exact hj k hk
  calc 𝐏 {ω : ℕ → ℕ | ∃ k : ℤ, len (ω 0) = k * d}
      ≤ 𝐏 ((fun ω : ℕ → ℕ => ω 0) ⁻¹' {j}ᶜ) := measure_mono hsub
    _ = geometricMeasure half {j}ᶜ :=
        (measurePreserving_eval_infinitePi _ 0).measure_preimage
          (measurableSet_singleton j).compl.nullMeasurableSet
    _ = 1 - geometricMeasure half {j} := prob_compl_eq_one_sub (measurableSet_singleton j)
    _ < 1 := by
        refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ?_
        rw [geometricMeasure_half_singleton]
        exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

private lemma nat_mul_two_pow_le {j : ℕ} (hj : 1 ≤ j) : j * 2 ^ (j + 1) ≤ 8 ^ (j * j) := by
  calc j * 2 ^ (j + 1) ≤ 2 ^ j * 2 ^ (j + 1) :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := j)).le
    _ = 2 ^ (j + (j + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (3 * (j * j)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    _ = 8 ^ (j * j) := by rw [pow_mul]; norm_num

private lemma le_len_mul_mass (r : ℝ) : r ≤ len (⌈r⌉₊ + 2) * (1 / 2) ^ (⌈r⌉₊ + 2 + 1) := by
  set j := ⌈r⌉₊ + 2 with hj
  rw [len_of_ne_one (by omega)]
  have h1 : (j : ℝ) * 2 ^ (j + 1) ≤ 8 ^ (j * j) := by
    exact_mod_cast nat_mul_two_pow_le (by omega)
  have h2 : r ≤ j := (Nat.le_ceil r).trans (by norm_cast; omega)
  rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]
  calc r * 2 ^ (j + 1) ≤ j * 2 ^ (j + 1) := by gcongr
    _ ≤ 8 ^ (j * j) := h1

/-- The atom at `len j` contributes `8 ^ (j * j) * 2^{-(j+1)}` to the mean, so it is infinite. -/
private lemma lintegral_len_eq_top :
    ∫⁻ ω, ENNReal.ofReal (len ((ω : ℕ → ℕ) 0)) ∂𝐏 = ⊤ := by
  have h1 : ∫⁻ ω, ENNReal.ofReal (len ((ω : ℕ → ℕ) 0)) ∂𝐏 =
      ∫⁻ j, ENNReal.ofReal (len j) ∂(geometricMeasure half) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => geometricMeasure half) 0).lintegral_comp
      (f := fun j => ENNReal.ofReal (len j)) measurable_from_nat
  rw [h1]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  set j := ⌈(r : ℝ)⌉₊ + 2
  calc (r : ℝ≥0∞) = ENNReal.ofReal r := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (len j * (1 / 2) ^ (j + 1)) :=
        ENNReal.ofReal_le_ofReal (le_len_mul_mass r)
    _ = ENNReal.ofReal (len j) * geometricMeasure half {j} := by
        rw [geometricMeasure_half_singleton, ENNReal.ofReal_mul (len_pos j).le]
    _ = ∫⁻ x in {j}, ENNReal.ofReal (len x) ∂(geometricMeasure half) :=
        (lintegral_singleton (fun x => ENNReal.ofReal (len x)) j).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (len x) ∂(geometricMeasure half) := setLIntegral_le_lintegral _ _

/-- At `t = 2 ^ (n + 5) * len (n + 2)`, a cycle of length `len (n + 3)` or more is longer than
`2 t`. -/
private lemma two_mul_time_lt (n : ℕ) : 2 * ((2 : ℝ) ^ (n + 5) * len (n + 2)) < len (n + 3) := by
  rw [len_of_ne_one (by omega), len_of_ne_one (by omega)]
  have h : 2 * (2 ^ (n + 5) * 8 ^ ((n + 2) * (n + 2))) < 8 ^ ((n + 3) * (n + 3)) := by
    have hl : 2 * (2 ^ (n + 5) * 8 ^ ((n + 2) * (n + 2))) =
        2 ^ (1 + (n + 5) + 3 * ((n + 2) * (n + 2))) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
      ring
    have hr : (8 : ℕ) ^ ((n + 3) * (n + 3)) = 2 ^ (3 * ((n + 3) * (n + 3))) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    rw [hl, hr]
    exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
  exact_mod_cast h

/-- The interval inequalities: if one of the first `2 ^ (n + 5)` indices is at least `n + 3`, then
at `t = 2 ^ (n + 5) * len (n + 2)` the first such cycle covers `t` with relative age at most
`1/2`. -/
private lemma mem_relativeAgeLE (n : ℕ) (ω : ℕ → ℕ)
    (hω : ∃ i, i < 2 ^ (n + 5) ∧ n + 3 ≤ ω i) :
    ω ∈ relativeAgeLE (fun i (ω : ℕ → ℕ) => len (ω i)) (2 ^ (n + 5) * len (n + 2)) (1 / 2) := by
  classical
  simp only [relativeAgeLE, renewalEpoch, Set.mem_ofPred_eq]
  set t : ℝ := 2 ^ (n + 5) * len (n + 2)
  obtain ⟨hmM, hmk⟩ := Nat.find_spec hω
  set m := Nat.find hω
  have hbefore : ∀ j < m, ω j ≤ n + 2 := fun j hj => by
    have hmin := Nat.find_min hω hj
    have hjM : j < 2 ^ (n + 5) := hj.trans hmM
    exact Nat.lt_succ_iff.1 (not_le.1 fun h' => hmin ⟨hjM, h'⟩)
  have hS_le : ∑ i ∈ Finset.range m, len (ω i) ≤ t := by
    calc ∑ i ∈ Finset.range m, len (ω i) ≤ ∑ _i ∈ Finset.range m, len (n + 2) :=
          Finset.sum_le_sum fun j hj => len_mono (hbefore j (Finset.mem_range.1 hj)) (by omega)
      _ = m * len (n + 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 2 ^ (n + 5) * len (n + 2) := by
          gcongr
          · exact (len_pos _).le
          · exact_mod_cast hmM.le
  have hS_nonneg : 0 ≤ ∑ i ∈ Finset.range m, len (ω i) :=
    Finset.sum_nonneg fun j _ => (len_pos _).le
  have hlong : 2 * t < len (ω m) := (two_mul_time_lt n).trans_le (len_mono hmk (by omega))
  have ht0 : 0 ≤ t := mul_nonneg (by positivity) (len_pos _).le
  refine ⟨m, hS_le, ?_, ?_⟩
  · rw [Finset.sum_range_succ]
    linarith
  · linarith

/-- The block event that all of the first `2 ^ (n + 5)` indices are below `n + 3` has probability
at most `(1 - 2^{-(n+4)}) ^ 2 ^ (n + 5) ≤ e^{-2} ≤ 1/3`. -/
private lemma prob_block_le (n : ℕ) :
    𝐏 (Set.pi (Finset.range (2 ^ (n + 5)) : Set ℕ) fun _ => Set.Iio (n + 3)) ≤
      ENNReal.ofReal (1 / 3) := by
  rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_Iio, Finset.prod_const, Finset.card_range]
  have hIio : geometricMeasure half (Set.Iio (n + 3)) ≤
      ENNReal.ofReal (1 - (1 / 2) ^ (n + 4)) := by
    have hdisj : Disjoint (Set.Iio (n + 3)) {n + 3} := by simp
    have hsum : geometricMeasure half (Set.Iio (n + 3)) + geometricMeasure half {n + 3} ≤ 1 := by
      rw [← measure_union hdisj (measurableSet_singleton _)]
      exact prob_le_one
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    rw [geometricMeasure_half_singleton] at hsum
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hsum
  have hx1 : (1 / 2 : ℝ) ^ (n + 4) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hreal : (1 - (1 / 2 : ℝ) ^ (n + 4)) ^ 2 ^ (n + 5) ≤ 1 / 3 := by
    have hmul : (2 : ℝ) ^ (n + 5) * (1 / 2) ^ (n + 4) = 2 := by
      rw [show n + 5 = (n + 4) + 1 by ring, pow_succ', mul_assoc, ← mul_pow]
      norm_num
    have h3 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    calc (1 - (1 / 2 : ℝ) ^ (n + 4)) ^ 2 ^ (n + 5)
        ≤ Real.exp (-(1 / 2) ^ (n + 4)) ^ 2 ^ (n + 5) :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (-2) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          linear_combination -hmul
      _ ≤ 1 / 3 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) h3
  calc geometricMeasure half (Set.Iio (n + 3)) ^ 2 ^ (n + 5)
      ≤ ENNReal.ofReal (1 - (1 / 2) ^ (n + 4)) ^ 2 ^ (n + 5) := by gcongr
    _ = ENNReal.ofReal ((1 - (1 / 2) ^ (n + 4)) ^ 2 ^ (n + 5)) :=
        (ENNReal.ofReal_pow (by linarith) _).symm
    _ ≤ ENNReal.ofReal (1 / 3) := ENNReal.ofReal_le_ofReal hreal

/-- At the times `t = 2 ^ (n + 5) * len (n + 2)`, the witness's relative age is at most `1/2`
with probability at least `2/3`. -/
private lemma two_thirds_le_prob_relativeAgeLE (n : ℕ) :
    ENNReal.ofReal (2 / 3) ≤
      𝐏 (relativeAgeLE (fun i (ω : ℕ → ℕ) => len (ω i)) (2 ^ (n + 5) * len (n + 2)) (1 / 2)) := by
  set F : Set (ℕ → ℕ) := Set.pi (Finset.range (2 ^ (n + 5)) : Set ℕ) fun _ => Set.Iio (n + 3)
  have hF : MeasurableSet F :=
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_Iio
  have hsubset : Fᶜ ⊆
      relativeAgeLE (fun i (ω : ℕ → ℕ) => len (ω i)) (2 ^ (n + 5) * len (n + 2)) (1 / 2) := by
    intro ω hω
    apply mem_relativeAgeLE n ω
    simp only [F, Set.mem_compl_iff, Set.mem_pi, Finset.coe_range, Set.mem_Iio] at hω
    push Not at hω
    exact hω
  calc ENNReal.ofReal (2 / 3) = 1 - ENNReal.ofReal (1 / 3) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
        norm_num
    _ ≤ 1 - 𝐏 F := tsub_le_tsub_left (prob_block_le n) 1
    _ = 𝐏 Fᶜ := (prob_compl_eq_one_sub hF).symm
    _ ≤ _ := measure_mono hsubset

/--
Resolved false: for i.i.d. non-lattice recurrence times with regularly varying tail of index `-α`,
`0 < α < 1` (e.g. Pareto), `A_t / D_t` converges in distribution to `U^{1/α}`, whose distribution
function `u^α` is not uniform (Blanchet–Glynn–Thorisson, Theorem 1; Angus–Ding in full generality).
Source: H. Thorisson, Some Open Probability Problems, Problem 1.1; resolution: J. Angus and Y. Ding,
On the ratio of current age to total life for null recurrent renewal processes, Statist. Probab.
Lett. (2020), https://www.sciencedirect.com/science/article/pii/S0167715220300481; first found by J.
Blanchet, P. Glynn and H. Thorisson, On the limiting ratio of current age to total life for null
recurrent renewal processes, arXiv:1503.08374, Angus-Ding, main results and Concluding remarks: if
the inter-arrival survival function is regularly varying with exponent -α, 0 ≤ α ≤ 1, and the mean
is infinite, then A(t)/C(t) ⇒ U^{1/α} with U uniform (lattice or not), "a definitive answer to the
problem posed in Thorisson (2011)"; Blanchet-Glynn-Thorisson, Theorem 1 (non-arithmetic, regularly
varying density, α ∈ (0, 1)), https://arxiv.org/abs/1503.08374.
-/
public theorem nullRecurrentRelativeAgeUniform_refuted : ¬ nullRecurrentRelativeAgeUniform := by
  intro h
  have hmeas : ∀ i, Measurable fun ω : ℕ → ℕ => len (ω i) := fun i =>
    (measurable_from_nat (f := len)).comp (measurable_pi_apply i)
  have hlaw : ∀ i, (𝐏).map (fun ω : ℕ → ℕ => len (ω i)) = (geometricMeasure half).map len := by
    intro i
    have hmap : ((𝐏).map fun f : ℕ → ℕ => f i).map len = (𝐏).map (len ∘ fun f : ℕ → ℕ => f i) :=
      Measure.map_map measurable_from_nat (measurable_pi_apply i)
    rw [Measure.infinitePi_map_eval] at hmap
    exact hmap.symm
  have key := h (ℕ → ℕ) 𝐏 (fun i ω => len (ω i)) hmeas
    (iIndepFun_infinitePi (P := fun _ : ℕ => geometricMeasure half) (X := fun _ => len)
      fun _ => measurable_from_nat)
    (fun i => ⟨(hmeas i).aemeasurable, (hmeas 0).aemeasurable, by rw [hlaw i, hlaw 0]⟩)
    (fun i ω => len_pos (ω i)) (fun d _ => prob_lattice_lt_one d) lintegral_len_eq_top
    (1 / 2) ⟨by norm_num, by norm_num⟩
  have hlt : ENNReal.ofReal (1 / 2) < ENNReal.ofReal (2 / 3) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (key.eventually (eventually_lt_nhds hlt))
  set n := ⌈T⌉₊
  have hTn : T ≤ 2 ^ (n + 5) * len (n + 2) := by
    have h1 : (n : ℝ) ≤ 2 ^ (n + 5) := by
      have hn : n < 2 ^ (n + 5) :=
        (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast hn.le
    have h2 : 1 ≤ len (n + 2) := by
      rw [len_of_ne_one (by omega)]
      exact one_le_pow₀ (by norm_num)
    calc T ≤ n := Nat.le_ceil T
      _ ≤ 2 ^ (n + 5) := h1
      _ = 2 ^ (n + 5) * 1 := (mul_one _).symm
      _ ≤ 2 ^ (n + 5) * len (n + 2) := by gcongr
  exact absurd (hT _ hTn) (not_lt.2 (two_thirds_le_prob_relativeAgeLE n))

end MathlibExt.Probability.NullRecurrentRenewalRelativeAgeAMR98Problem0001Wanted
