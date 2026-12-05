/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent
public import MathlibExt.Probability.ChineseRestaurantUniformTable
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpChainLaw
public import MathlibExt.Probability.Quantile
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Domains.Biology.PopulationGenetics.ChineseRestaurant
import MathlibExt.Probability.ProbabilityMassFunction.MapBind
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Minimal clade size in the Bolthausen–Sznitman coalescent

The Λ-coalescent `(Π_t)` of a sample of `n` genes (Pitman 1999; Sagitov 1999) is the
continuous-time Markov chain on the partitions of the sample `Fin n` of
`Domains.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent`: while there are `b`
blocks, each given set of `k ≥ 2` of them merges into one block at Pitman's rate `λ_{b,k}`
(`LambdaCoalescent.mergerRate`). It is the path process started from the partition into
singletons and driven by i.i.d. steps `ω` of law `LambdaPartitionCoalescent.inputMeasure Λ n`;
its states are those of its jump chain (`ProbabilityTheory.ctmcJumpChain`), which, while there
are `b ≥ 2` blocks and `λ_b > 0`, merges a given set of `k` of the `b` blocks with probability
`λ_{b,k} / λ_b`, where `λ_b` is the total merger rate. The **Bolthausen–Sznitman coalescent** is
the Λ-coalescent with `Λ` uniform on `[0, 1]` (`volume`), for which
`λ_{b,k} = (k - 2)! (b - k)! / (b - 1)!` for `2 ≤ k ≤ b`, and `λ_b = b - 1` for `b ≥ 1`
(`LambdaCoalescent.mergerRate_volume`, `LambdaCoalescent.totalMergerRate_volume`).

For an individual `I` of the sample let `E_n = inf {t ≥ 0 : C_I(Π_t) ≠ {I}}` be the length of
its external branch, where `C_I(η)` is the block of `I` in `η`. The **minimal clade** of `I` is
`C_I(Π_{E_n})`, its block right after the first merger in which it takes part, and its size
`X_n = |C_I(Π_{E_n})|`, for `I` uniform and independent of the coalescent, is the **minimal
clade size**. This file reads `X_n` off the jump chain: `minimalCladeSize I ω` is the size of the
block of `I` in the first state of the jump chain in which `I` is not alone, among its first `n`
states (`1` if there is none) (`minimalClade`), on the probability space `individualMeasure Λ n`.
For almost every `ω` the jump chain moves only by mergers and stays put once no merger can
happen, and then `minimalCladeSize I ω` is `|C_I(Π_{E_n})|`; this identification is not proved
here, and the theorems below are about `minimalCladeSize`.

**Theorem** (Freund and Siri-Jégousse 2014, Theorem 1; Theorem 2.2 of the preprint
arXiv:1301.2908v2). In the Bolthausen–Sznitman `n`-coalescent, `n ≥ 2`, `X_n - 1` has the law of
the size of a uniformly chosen table of the standard Chinese restaurant process with `n - 1`
customers (`ChineseRestaurant.uniformTableSize`), and `log X_n / log n` converges in distribution
to the uniform law on `[0, 1]`. In particular `X_n` takes values in `{2, …, n}`, which the
preprint's Theorem 2.2 also states.

Freund and Siri-Jégousse deduce the law from the construction of the jump chain by cutting a
random recursive tree (Goldschmidt and Martin 2005). Here it is proved from the first-jump
recursion of the jump chain instead, whose law is that of the discrete-time chain with the
probabilities above (`ProbabilityTheory.ctmcInputMeasure_ctmcJumpPrefix_eq`). Let
`e_r = E[1 / (K_r + 1)]`, where `K_r` is the number of tables of the standard Chinese restaurant
process with `r` customers (`ChineseRestaurant.meanInvTablesAddOne`). If `i` is alone in a partition
with `m` other blocks, the minimal clade of `i` is `i` together with a given set of `a ≥ 1` of these
blocks with probability `(a - 1)! r! / (a + r)! · e_r`, where `r = m - a`. This solves the
first-jump recursion because
`(r + 1) e_r = 1 + ∑_{k = 2}^{r} (r + 1 - k) / (k (k - 1)) · e_{r + 1 - k}`, which follows from
`∑_{s = 1}^{n} e_{n - s} / s = 1`, the total mass of the law of a uniformly chosen table
(`ChineseRestaurant.sum_meanInvTablesAddOne_div`). From the partition into singletons it gives
`P(X_n = j + 1) = e_{n - 1 - j} / j`, the probability that a uniformly chosen table of `CRP(n - 1)`
has `j` customers (`ChineseRestaurant.uniformTableSize_one_apply`). For the limit,
`e_r ≥ 1 / (H_r + 1)` since `E[K_r] = H_r`, the harmonic number; with the same normalisation this
squeezes the cumulative distribution function of `log X_n / log n` at `x ∈ (0, 1)` between
`H_L / (H_{n - 1} + 1)` and `(H_L + 1) / (H_{n - 1} + 1)`, where `L = ⌊n ^ x⌋ - 1`, and both bounds
tend to `x`. The quantile functions then converge almost everywhere on `[0, 1]`, which gives
convergence in distribution (inverse transform sampling,
`ProbabilityTheory.map_cdfQuantile_restrict_Icc`).

## Main definitions

* `MinimalClade.minimalClade i ps`: the minimal clade of `i` along a list of partitions.
* `MinimalClade.minimalCladeSize i ω`: the size of the block of `i` in the first state of the
  jump chain driven by the steps `ω` in which `i` is not alone; for almost every `ω`, the minimal
  clade size of `i`.
* `MinimalClade.individualMeasure Λ n`: a uniformly chosen individual and, independently, the
  steps driving the Λ-coalescent.

## Main results

* `MinimalClade.map_inputMeasure_minimalCladeSize`: for every individual `i`, the minimal clade
  size of `i` in the Bolthausen–Sznitman `n`-coalescent is one more than the size of a uniformly
  chosen table of `CRP(n - 1)`.
* `MinimalClade.map_individualMeasure_minimalCladeSize`: the same for a uniformly chosen
  individual.
* `MinimalClade.tendstoInDistribution_log_minimalCladeSize`: `log X_n / log n → U[0, 1]` in
  distribution.
* `MinimalClade.minimalClade_bolthausenSznitman`: the theorem above.

## References

* F. Freund and A. Siri-Jégousse, *Minimal clade size in the Bolthausen–Sznitman coalescent*,
  J. Appl. Probab. 51 (2014), 657–668, doi:10.1239/jap/1409932665, Theorem 1 (p. 661) and
  Lemma 2(c) with the remark after it (p. 662); in the preprint arXiv:1301.2908v2 these are
  Theorem 2.2 and Lemma 2.3 c).
* S. Sagitov, *The general coalescent with asynchronous mergers of ancestral lines*,
  J. Appl. Probab. 36 (1999), 1116–1125.
* C. Goldschmidt and J. B. Martin, *Random recursive trees and the Bolthausen–Sznitman
  coalescent*, Electron. J. Probab. 10 (2005), 718–745.
* J. Pitman, *Coalescents with multiple collisions*, Ann. Probab. 27 (1999), 1870–1902.
* E. Bolthausen and A.-S. Sznitman, *On Ruelle's probability cascades and an abstract cavity
  method*, Comm. Math. Phys. 197 (1998), 247–276.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Domains.Biology.PopulationGenetics.Coalescent.MinimalClade

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent
open MathlibExt.Biology.PopulationGenetics.ChineseRestaurant

/-! ### The minimal clade along the jump chain -/

variable {n : ℕ}

private lemma sum_range_succ_eq_sum_Icc_two {x : ℕ} (f : ℕ → ℝ) (h0 : f 0 = 0)
    (h1 : f 1 = 0) : ∑ k ∈ range (x + 1), f k = ∑ k ∈ Icc 2 x, f k := by
  symm
  refine sum_subset (fun k hk ↦ ?_) fun k hk hk' ↦ ?_
  · simp only [mem_Icc, mem_range] at hk ⊢
    omega
  · simp only [mem_Icc, mem_range, not_and_or, not_le] at hk hk'
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact h0
    · exact h1

/-- The **minimal clade** of the individual `i` along a list of partitions: the block of `i` in
the first partition of the list in which it is not the singleton `{i}`; `{i}` if there is none.
When the list is the successive states of a chain that moves by mergers, starting from a
partition in which `i` is alone, this is the block of `i` right after the first merger in which
`i` takes part. -/
def minimalClade (i : Fin n) (ps : List (SamplePartition n)) : Finset (Fin n) :=
  match ps.find? fun π ↦ π.part i ≠ {i} with
  | some π => π.part i
  | none => {i}

/-- The **minimal clade size** of the individual `i` in the coalescent of a sample of `n` genes
driven by the steps `ω`. For every `ω`, it is the size of the block of `i` in the first of the
states `Y 0, …, Y (n - 1)` of the jump chain started from the partition into singletons `⊥`
(`ProbabilityTheory.ctmcJumpChain`, `ProbabilityTheory.ctmcJumpPrefix`) in which `i` is not
alone, and `1` if there is none. The coalescent is the path process
(`ProbabilityTheory.ctmcPath`) started from `⊥`, whose states are those of its jump chain; under
the law `LambdaPartitionCoalescent.inputMeasure Λ n` of the steps it is the Λ-coalescent. When
the jump chain moves by mergers, each merging at least two blocks, and stays put once no merger
can happen, every merger happens within the first `n - 1` jumps, and the value is the size of the
block of `i` right after the first merger in which `i` takes part, and `1` if `i` takes part in
none. -/
def minimalCladeSize (i : Fin n) (ω : ℕ → (SamplePartition n → SamplePartition n) × ℝ) : ℕ :=
  #(minimalClade i (ctmcJumpPrefix ⊥ ω (n - 1)))

/-- The minimal clade size of an individual is a measurable function of the steps. -/
theorem measurable_minimalCladeSize (i : Fin n) : Measurable (minimalCladeSize (n := n) i) :=
  measurable_comp_ctmcJumpPrefix ⊥ (n - 1) fun ps ↦ #(minimalClade i ps)

/-! ### Merging a set of blocks -/

/-- Merge the blocks of `π` in `s` into one (`Finpartition.mergeParts`); nothing
changes when `s` is not a nonempty set of blocks of `π`. -/
private def merge (π : SamplePartition n) (s : Finset (Finset (Fin n))) : SamplePartition n :=
  if h : s ⊆ π.parts ∧ s.Nonempty then π.mergeParts s h.1 h.2 else π

private lemma parts_merge {π : SamplePartition n} {s : Finset (Finset (Fin n))}
    (hs : s ⊆ π.parts) (hne : s.Nonempty) :
    (merge π s).parts = insert (s.sup id) (π.parts \ s) := by
  rw [merge, dite_eq_left ⟨hs, hne⟩]
  rfl

private lemma card_parts_merge {π : SamplePartition n} {s : Finset (Finset (Fin n))}
    (hs : s ⊆ π.parts) (h2 : 2 ≤ #s) :
    #(merge π s).parts + #s = #π.parts + 1 := by
  have hne : s.Nonempty := card_pos.1 (by omega)
  rw [merge, dite_eq_left ⟨hs, hne⟩]
  exact Finpartition.card_mergeParts hs hne h2

open scoped Classical in
/-- The mergers of `π` are the partitions that merge a set of at least two of its blocks
(`LambdaPartitionCoalescent.sum_isMultiMerge_eq_sum_mergeParts`). -/
private lemma sum_isMultiMerge (π : SamplePartition n) (f : SamplePartition n → ℝ) :
    ∑ ρ ∈ univ.filter (IsMultiMerge π), f ρ =
      ∑ s ∈ π.parts.powerset.filter (2 ≤ #·), f (merge π s) := by
  rw [sum_isMultiMerge_eq_sum_mergeParts, ← sum_attach (π.parts.powerset.filter (2 ≤ #·))]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [merge, dite_eq_left ⟨mem_powerset.1 (mem_filter.1 s.2).1,
    card_pos.1 (zero_lt_two.trans_le (mem_filter.1 s.2).2)⟩]

/-! ### Identities for `e_r = E[1 / (K_r + 1)]` and the first-jump weights -/

local notation "e" => meanInvTablesAddOne

private lemma meanInv_zero : e 0 = 1 := by
  have h := sum_meanInvTablesAddOne_div (n := 1) le_rfl
  simpa using h

/-- `(r + 1)` times the normalisation at `r + 1`, split. -/
private lemma sum_mul_meanInv_add (r : ℕ) :
    ∑ k ∈ Icc 1 r, ((r + 1 - k : ℕ) : ℝ) * e (r + 1 - k) / k + ∑ j ∈ range (r + 1), e j =
      r + 1 := by
  have hN := sum_meanInvTablesAddOne_div (n := r + 1) (by omega)
  have h1 : ∑ k ∈ Icc 1 (r + 1), ((r + 1 : ℕ) : ℝ) * (e (r + 1 - k) / k) = r + 1 := by
    rw [← mul_sum, hN]
    push_cast
    ring
  have h2 : ∀ k ∈ Icc 1 (r + 1), ((r + 1 : ℕ) : ℝ) * (e (r + 1 - k) / k) =
      ((r + 1 - k : ℕ) : ℝ) * e (r + 1 - k) / k + e (r + 1 - k) := by
    intro k hk
    rw [mem_Icc] at hk
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [Nat.cast_sub hk.2]
    field_simp
    push_cast
    ring
  rw [sum_congr rfl h2, sum_add_distrib, sum_Icc_succ_top (by omega)] at h1
  have h3 : ∑ k ∈ Icc 1 (r + 1), e (r + 1 - k) = ∑ j ∈ range (r + 1), e j := by
    rw [← sum_range_reflect]
    rw [show Icc 1 (r + 1) = (range (r + 1)).map (addRightEmbedding 1) by
      ext k
      simp only [mem_Icc, mem_map, mem_range, addRightEmbedding_apply]
      constructor
      · intro hk
        exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        omega, sum_map]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    simp only [addRightEmbedding_apply]
    congr 1
    omega
  rw [h3] at h1
  simpa using h1

/-- The recursion `(r + 1) e_r = 1 + ∑_{k = 2}^{r} (r + 1 - k) / (k (k - 1)) e_{r + 1 - k}`. -/
private lemma succ_mul_meanInv (r : ℕ) :
    ((r : ℝ) + 1) * e r =
      1 + ∑ k ∈ Icc 2 r, ((r + 1 - k : ℕ) : ℝ) / (k * (k - 1)) * e (r + 1 - k) := by
  rcases r with _ | q
  · simp [meanInv_zero]
  have hD := sum_mul_meanInv_add (q + 1)
  have hD' := sum_mul_meanInv_add q
  have hsplit : ∀ k ∈ Icc 2 (q + 1), ((q + 1 + 1 - k : ℕ) : ℝ) / (k * (k - 1)) *
      e (q + 1 + 1 - k) = ((q + 1 + 1 - k : ℕ) : ℝ) * e (q + 1 + 1 - k) / ((k - 1 : ℕ) : ℝ) -
        ((q + 1 + 1 - k : ℕ) : ℝ) * e (q + 1 + 1 - k) / k := by
    intro k hk
    rw [mem_Icc] at hk
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hk1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k - 1 ≠ 0 by omega)
    rw [Nat.cast_sub (show 1 ≤ k by omega)] at hk1 ⊢
    push_cast at hk1 ⊢
    have hk1' : (k : ℝ) - 1 ≠ 0 := hk1
    field_simp
    ring
  rw [sum_congr rfl hsplit, sum_sub_distrib]
  have hA : ∑ k ∈ Icc 2 (q + 1), ((q + 1 + 1 - k : ℕ) : ℝ) * e (q + 1 + 1 - k) /
      ((k - 1 : ℕ) : ℝ) = ∑ k ∈ Icc 1 q, ((q + 1 - k : ℕ) : ℝ) * e (q + 1 - k) / k := by
    rw [show Icc 2 (q + 1) = (Icc 1 q).map (addRightEmbedding 1) by
      rw [map_add_right_Icc], sum_map]
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [addRightEmbedding_apply]
    rw [show q + 1 + 1 - (k + 1) = q + 1 - k by omega, Nat.add_sub_cancel]
  have hB : ∑ k ∈ Icc 2 (q + 1), ((q + 1 + 1 - k : ℕ) : ℝ) * e (q + 1 + 1 - k) / k =
      ∑ k ∈ Icc 1 (q + 1), ((q + 1 + 1 - k : ℕ) : ℝ) * e (q + 1 + 1 - k) / k -
        (q + 1) * e (q + 1) := by
    rw [← add_sum_Ioc_eq_sum_Icc (show 1 ≤ q + 1 by omega),
      show (2 : ℕ) = 1 + 1 from rfl, Icc_add_one_left_eq_Ioc]
    simp
  rw [hA, hB]
  rw [sum_range_succ (n := q + 1)] at hD
  push_cast at hD hD' ⊢
  linarith

/-- `(a - 1)! r! / (a + r)! · e_r` for `a ≥ 1`, and `0` for `a = 0`: the probability that the
minimal clade of an individual is the individual together with `a` given blocks, while `r`
other blocks remain (`toReal_cladeLaw`). -/
private def cladeWeight (a r : ℕ) : ℝ :=
  if a = 0 then 0 else ((a - 1).factorial * r.factorial / (a + r).factorial : ℝ) * e r

/-- For `m ≥ 1`, the probability that the jump of the Bolthausen–Sznitman coalescent with
`m + 1` blocks merges a given set of `k` blocks. -/
private def bsWeight (m k : ℕ) : ℝ :=
  mergerRate volume (m + 1) k / totalMergerRate volume (m + 1)

private lemma bsWeight_of_lt_two {m k : ℕ} (hk : k < 2) : bsWeight m k = 0 := by
  simp [bsWeight, mergerRate, show ¬ 2 ≤ k by omega]

private lemma bsWeight_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (hkm : k ≤ m + 1) :
    bsWeight m k = (k - 2).factorial * (m + 1 - k).factorial / (m.factorial * m) := by
  rw [bsWeight, mergerRate_volume hk hkm, totalMergerRate_volume (by omega), Nat.add_sub_cancel]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  push_cast
  rw [add_sub_cancel_right]
  field_simp

private lemma sum_Icc_two_inv {a : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Icc 2 a, 1 / ((k : ℝ) * (k - 1)) = 1 - 1 / a := by
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    have : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    have h1 : (a : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

/-- The first-jump identity for `cladeWeight`: with `m = a + r ≥ 1` other blocks, the minimal
clade is the individual and `a` given blocks if the next merger is exactly these, or if it
merges `k` of the other `r` blocks, or `k` of the `a` given ones, and the identity holds
afterwards. -/
private lemma cladeWeight_rec {a r : ℕ} (hm : 1 ≤ a + r) :
    cladeWeight a r = bsWeight (a + r) (a + 1) +
      ∑ k ∈ range (r + 1), (r.choose k : ℝ) * bsWeight (a + r) k * cladeWeight a (r + 1 - k) +
      ∑ k ∈ range (a + 1), (a.choose k : ℝ) * bsWeight (a + r) k *
        cladeWeight (a + 1 - k) r := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [cladeWeight, bsWeight_of_lt_two]
  have hm0 : ((a + r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show a + r ≠ 0 by omega)
  have hmf : ((a + r).factorial : ℝ) ≠ 0 := by positivity
  have h3 : ∑ k ∈ range (a + 1), (a.choose k : ℝ) * bsWeight (a + r) k *
      cladeWeight (a + 1 - k) r =
      a.factorial * r.factorial / ((a + r).factorial * (a + r : ℕ)) * e r * (1 - 1 / a) := by
    rw [sum_range_succ_eq_sum_Icc_two _ (by simp [bsWeight_of_lt_two])
      (by simp [bsWeight_of_lt_two]), ← sum_Icc_two_inv ha, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Icc] at hk
    rw [bsWeight_eq hm hk.1 (by omega), cladeWeight, ite_eq_right (by omega),
      show a + 1 - k - 1 = a - k by omega, show a + 1 - k + r = a + r + 1 - k by omega]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hc := Nat.choose_mul_factorial_mul_factorial (show j + 2 ≤ a by omega)
    rw [Nat.factorial_succ, Nat.factorial_succ] at hc
    have hc' : (a.choose (j + 2) : ℝ) * ((j + 1 + 1) * ((j + 1) * j.factorial)) *
        (a - (j + 2)).factorial = a.factorial := by exact_mod_cast hc
    have hf : ((a + r + 1 - (j + 2)).factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, ← hc']
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hj2 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    rw [show (j : ℝ) + 2 - 1 = j + 1 by ring, show (j : ℝ) + 2 = j + 1 + 1 by ring]
    field_simp
  have h2 : ∑ k ∈ range (r + 1), (r.choose k : ℝ) * bsWeight (a + r) k *
      cladeWeight a (r + 1 - k) =
      (a - 1).factorial * r.factorial / ((a + r).factorial * (a + r : ℕ)) *
        ∑ k ∈ Icc 2 r, ((r + 1 - k : ℕ) : ℝ) / (k * (k - 1)) * e (r + 1 - k) := by
    rw [sum_range_succ_eq_sum_Icc_two _ (by simp [bsWeight_of_lt_two])
      (by simp [bsWeight_of_lt_two]), mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_Icc] at hk
    rw [bsWeight_eq hm hk.1 (by omega), cladeWeight, ite_eq_right (by omega),
      show a + (r + 1 - k) = a + r + 1 - k by omega]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hc := Nat.choose_mul_factorial_mul_factorial (show j + 2 ≤ r by omega)
    rw [Nat.factorial_succ, Nat.factorial_succ] at hc
    have hc' : (r.choose (j + 2) : ℝ) * ((j + 1 + 1) * ((j + 1) * j.factorial)) *
        (r - (j + 2)).factorial = r.factorial := by exact_mod_cast hc
    have hr : (r + 1 - (j + 2)).factorial = (r + 1 - (j + 2)) * (r - (j + 2)).factorial := by
      rw [show r + 1 - (j + 2) = (r - (j + 2)) + 1 by omega, Nat.factorial_succ]
    have hf : ((a + r + 1 - (j + 2)).factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, hr, ← hc']
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hj2 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast [show j + 2 ≤ r + 1 by omega]
    rw [show (j : ℝ) + 2 - 1 = j + 1 by ring, show (j : ℝ) + 2 = j + 1 + 1 by ring]
    field_simp
  have hS : ∑ k ∈ Icc 2 r, ((r + 1 - k : ℕ) : ℝ) / (k * (k - 1)) * e (r + 1 - k) =
      ((r : ℝ) + 1) * e r - 1 := by linarith [succ_mul_meanInv r]
  rw [h2, h3, hS, bsWeight_eq hm (by omega) (by omega),
    cladeWeight, ite_eq_right (by omega), show a + 1 - 2 = a - 1 by omega,
    show a + r + 1 - (a + 1) = r by omega]
  have ha' : a.factorial = a * (a - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  rw [ha']
  push_cast
  field_simp
  ring

/-! ### The minimal clade, one jump at a time -/

/-- An expectation over one jump of the Bolthausen–Sznitman coalescent with at least two
blocks: a set `s` of blocks merges with probability `λ_{b, |s|} / λ_b`. -/
private lemma sum_ctmcJumpPMF_volume {π : SamplePartition n} (hb : 2 ≤ #π.parts)
    (h : SamplePartition n → ℝ) :
    ∑ π', ((isRateMatrix_rateMatrix volume n).ctmcJumpPMF π π').toReal * h π' =
      ∑ s ∈ π.parts.powerset, bsWeight (#π.parts - 1) #s * h (merge π s) := by
  classical
  set b := #π.parts with hb_def
  have hT : totalMergerRate volume b ≠ 0 := by
    rw [totalMergerRate_volume (by omega)]
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hself : ¬ IsMultiMerge π π := fun h ↦ by simp [IsMultiMerge] at h
  have hjump : ∀ π', ctmcJumpMatrix (rateMatrix volume n) π π' =
      if IsMultiMerge π π' then
        mergerRate volume b (b + 1 - #π'.parts) / totalMergerRate volume b else 0 := by
    intro π'
    have hQ : rateMatrix volume n π π ≠ 0 := by
      rw [rateMatrix_self]
      exact neg_ne_zero.2 hT
    rw [ctmcJumpMatrix, ite_eq_right hQ, rateMatrix_self, neg_neg]
    by_cases hπ : π = π'
    · subst hπ
      rw [ite_eq_left rfl, ite_eq_right hself]
    · rw [ite_eq_right hπ]
      simp only [rateMatrix, Matrix.of_apply, hπ, ite_false]
      split_ifs <;> first | rfl | exact zero_div _
  have hpmf : ∀ π', ((isRateMatrix_rateMatrix volume n).ctmcJumpPMF π π').toReal =
      ctmcJumpMatrix (rateMatrix volume n) π π' := fun π' ↦
    ENNReal.toReal_ofReal ((isRateMatrix_rateMatrix volume n).ctmcJumpMatrix_nonneg π π')
  simp_rw [hpmf, hjump, ite_mul, zero_mul]
  rw [← sum_filter, sum_isMultiMerge]
  rw [← sum_filter_add_sum_filter_not π.parts.powerset (2 ≤ #·)]
  rw [sum_eq_zero (s := π.parts.powerset.filter fun s ↦ ¬ 2 ≤ #s) fun s hs ↦ by
    rw [bsWeight_of_lt_two (by simpa using (mem_filter.1 hs).2), zero_mul], add_zero]
  refine sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hs, h2⟩ := mem_filter.1 hs
  have hc := card_parts_merge (mem_powerset.1 hs) h2
  rw [bsWeight, show b + 1 - #(merge π s).parts = #s by omega, Nat.sub_add_cancel (by omega)]

private lemma minimalClade_cons_of_eq {i : Fin n} {π : SamplePartition n}
    (h : π.part i = {i}) (ps : List (SamplePartition n)) :
    minimalClade i (π :: ps) = minimalClade i ps := by
  simp [minimalClade, h]

private lemma minimalClade_cons_of_ne {i : Fin n} {π : SamplePartition n}
    (h : π.part i ≠ {i}) (ps : List (SamplePartition n)) :
    minimalClade i (π :: ps) = π.part i := by
  simp [minimalClade, h]

variable {Q : Matrix (SamplePartition n) (SamplePartition n) ℝ} (hQ : IsRateMatrix Q)

/-- Once the block of `i` is not `{i}`, the minimal clade is that block. -/
private lemma map_ctmcJumpPath_minimalClade_of_ne {i : Fin n} {π : SamplePartition n}
    (h : π.part i ≠ {i}) (k : ℕ) :
    (ctmcJumpPath hQ k π).map (minimalClade i) = PMF.pure (π.part i) := by
  rcases k with _ | k
  · rw [ctmcJumpPath, PMF.pure_map, minimalClade_cons_of_ne h]
  · rw [ctmcJumpPath_succ, PMF.map_bind]
    simp_rw [PMF.map_comp]
    have : (minimalClade i ∘ List.cons π) = Function.const _ (π.part i) := by
      funext ps
      exact minimalClade_cons_of_ne h ps
    simp_rw [this, PMF.map_const, PMF.bind_const]

/-- While `i` is alone, its minimal clade is that of the path after the next jump. -/
private lemma map_ctmcJumpPath_minimalClade_succ_of_eq {i : Fin n} {π : SamplePartition n}
    (h : π.part i = {i}) (k : ℕ) :
    (ctmcJumpPath hQ (k + 1) π).map (minimalClade i) =
      (hQ.ctmcJumpPMF π).bind fun π' ↦ (ctmcJumpPath hQ k π').map (minimalClade i) := by
  rw [ctmcJumpPath_succ, PMF.map_bind]
  simp_rw [PMF.map_comp]
  have : (minimalClade i ∘ List.cons π) = minimalClade i := by
    funext ps
    exact minimalClade_cons_of_eq h ps
  rw [this]

private lemma part_merge_of_mem {i : Fin n} {π : SamplePartition n}
    {s : Finset (Finset (Fin n))} (hs : s ⊆ π.parts) {B : Finset (Fin n)} (hB : B ∈ s)
    (hiB : i ∈ B) : (merge π s).part i = s.sup id := by
  refine Finpartition.part_eq_of_mem _ ?_ ?_
  · rw [parts_merge hs ⟨B, hB⟩]
    exact mem_insert_self _ _
  · exact mem_sup.2 ⟨B, hB, hiB⟩

private lemma part_merge_of_notMem {i : Fin n} {π : SamplePartition n}
    {s : Finset (Finset (Fin n))} (hs : s ⊆ π.parts) (hi : {i} ∈ π.parts) (his : {i} ∉ s) :
    (merge π s).part i = {i} := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [merge, dite_eq_right (by simp)]
    exact Finpartition.part_eq_of_mem _ hi (mem_singleton_self _)
  refine Finpartition.part_eq_of_mem _ ?_ (mem_singleton_self _)
  rw [parts_merge hs hne]
  exact mem_insert_of_mem (mem_sdiff.2 ⟨hi, his⟩)

/-! ### Sums over pairs of disjoint sets of blocks -/

private lemma sum_powerset_sum_powerset_sdiff {α : Type*} [DecidableEq α] (O : Finset α)
    (F : Finset α → Finset α → ℝ) :
    ∑ s ∈ O.powerset, ∑ A ∈ (O \ s).powerset, F s A =
      ∑ A ∈ O.powerset, ∑ s ∈ (O \ A).powerset, F s A := by
  refine sum_comm' fun s A ↦ ?_
  simp only [mem_powerset, subset_sdiff]
  constructor
  · rintro ⟨hs, hA, hd⟩
    exact ⟨⟨hs, hd.symm⟩, hA⟩
  · rintro ⟨⟨hs, hd⟩, hA⟩
    exact ⟨hs, hA, hd.symm⟩

private lemma sum_powerset_sum_powerset_union {α : Type*} [DecidableEq α] (O : Finset α)
    (G : Finset α → Finset α → ℝ) :
    ∑ s ∈ O.powerset, ∑ A ∈ (O \ s).powerset, G s (s ∪ A) =
      ∑ B ∈ O.powerset, ∑ s ∈ B.powerset, G s B := by
  have hre : ∀ s ∈ O.powerset, ∑ A ∈ (O \ s).powerset, G s (s ∪ A) =
      ∑ B ∈ O.powerset.filter (s ⊆ ·), G s B := by
    intro s hs
    rw [mem_powerset] at hs
    refine sum_nbij' (s ∪ ·) (· \ s) (fun A hA ↦ ?_) (fun B hB ↦ ?_) (fun A hA ↦ ?_)
      (fun B hB ↦ ?_) fun _ _ ↦ rfl
    · simp only [mem_powerset, mem_filter, subset_sdiff] at hA ⊢
      exact ⟨union_subset hs hA.1, subset_union_left⟩
    · simp only [mem_powerset, mem_filter] at hB ⊢
      exact sdiff_subset_sdiff hB.1 le_rfl
    · simp only [mem_powerset, subset_sdiff] at hA
      exact union_sdiff_cancel_left hA.2.symm
    · simp only [mem_powerset, mem_filter] at hB
      exact union_sdiff_of_subset hB.2
  rw [sum_congr rfl hre]
  refine sum_comm' fun s B ↦ ?_
  simp only [mem_powerset, mem_filter]
  constructor
  · rintro ⟨-, hB, hsB⟩
    exact ⟨hsB, hB⟩
  · rintro ⟨hsB, hB⟩
    exact ⟨hsB.trans hB, hB, hsB⟩

/-! ### The law of the minimal clade -/

/-- A set of blocks other than `{i}`, together with `i`. -/
private lemma sup_insert_singleton (i : Fin n) (A : Finset (Finset (Fin n))) :
    (insert {i} A).sup id = insert i (A.sup id) := by
  rw [sup_insert, id, insert_eq]

private lemma insert_sup_ne_singleton {i : Fin n} {π : SamplePartition n} (hi : {i} ∈ π.parts)
    {A : Finset (Finset (Fin n))} (hA : A ⊆ π.parts.erase {i}) (hne : A.Nonempty) :
    insert i (A.sup id) ≠ {i} := by
  obtain ⟨B, hB⟩ := hne
  have hB' := hA hB
  rw [mem_erase] at hB'
  obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hB'.2
  intro h
  have hxi : x ∈ ({i} : Finset (Fin n)) := h ▸ mem_insert_of_mem (mem_sup.2 ⟨B, hB, hx⟩)
  rw [mem_singleton] at hxi
  subst hxi
  exact hB'.1 (π.eq_of_mem_parts hB'.2 hi hx (mem_singleton_self x))

/-- **The law of the minimal clade** in the Bolthausen–Sznitman coalescent, from a partition
with `b ≥ 2` blocks in which `i` is alone, and at least `b - 1` jumps: the minimal clade is `i`
together with the blocks of a set `A` of the other `m = b - 1` blocks with probability
`cladeWeight |A| (m - |A|)`. -/
private lemma toReal_cladeLaw (i : Fin n) : ∀ (k : ℕ) (π : SamplePartition n),
    2 ≤ #π.parts → #π.parts ≤ k + 1 → π.part i = {i} → ∀ T : Finset (Fin n),
    (((ctmcJumpPath (isRateMatrix_rateMatrix volume n) k π).map (minimalClade i)) T).toReal =
      ∑ A ∈ (π.parts.erase {i}).powerset,
        cladeWeight #A (#π.parts - 1 - #A) * if insert i (A.sup id) = T then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro π h2 h1
    omega
  | succ k ih =>
  intro π h2 hk hi T
  have hmem : {i} ∈ π.parts := hi ▸ π.part_mem.2 (mem_univ i)
  have hcardO : #(π.parts.erase {i}) = #π.parts - 1 := card_erase_of_mem hmem
  have hOp : π.parts.erase {i} ⊆ π.parts := erase_subset _ _
  have hiO : {i} ∉ π.parts.erase {i} := notMem_erase _ _
  rw [map_ctmcJumpPath_minimalClade_succ_of_eq _ hi, PMF.toReal_bind_apply_of_fintype,
    sum_ctmcJumpPMF_volume h2 fun π' ↦
      (((ctmcJumpPath (isRateMatrix_rateMatrix volume n) k π').map (minimalClade i)) T).toReal]
  have hpw : π.parts.powerset = (insert {i} (π.parts.erase {i})).powerset := by
    rw [insert_erase hmem]
  rw [hpw, sum_powerset_insert hiO]
  -- the mergers that involve `{i}`
  have hsecond : ∀ A ∈ (π.parts.erase {i}).powerset,
      bsWeight (#π.parts - 1) #(insert {i} A) *
        (((ctmcJumpPath (isRateMatrix_rateMatrix volume n) k (merge π (insert {i} A))).map
          (minimalClade i)) T).toReal =
      bsWeight (#π.parts - 1) (#A + 1) *
        if insert i (A.sup id) = T then 1 else 0 := by
    intro A hA
    rw [mem_powerset] at hA
    rw [card_insert_of_notMem fun h ↦ hiO (hA h)]
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp [bsWeight_of_lt_two]
    have hs : insert {i} A ⊆ π.parts := insert_subset hmem (hA.trans hOp)
    have hpart := part_merge_of_mem hs (mem_insert_self _ _) (mem_singleton_self i)
    rw [sup_insert_singleton] at hpart
    rw [map_ctmcJumpPath_minimalClade_of_ne _
      (hpart ▸ insert_sup_ne_singleton hmem hA hne), hpart, PMF.pure_apply]
    rcases eq_or_ne (insert i (A.sup id)) T with h | h
    · simp [h]
    · simp [h, h.symm]
  rw [sum_congr rfl hsecond]
  -- the mergers that do not involve `{i}`
  have hfirst : ∀ s ∈ (π.parts.erase {i}).powerset,
      bsWeight (#π.parts - 1) #s *
        (((ctmcJumpPath (isRateMatrix_rateMatrix volume n) k (merge π s)).map
          (minimalClade i)) T).toReal =
      ∑ A ∈ ((π.parts.erase {i}) \ s).powerset, bsWeight (#π.parts - 1) #s *
          (cladeWeight #A (#π.parts - 1 + 1 - #s - #A) *
            if insert i (A.sup id) = T then 1 else 0) +
        ∑ A ∈ ((π.parts.erase {i}) \ s).powerset, bsWeight (#π.parts - 1) #s *
          (cladeWeight (#A + 1) (#π.parts - 1 - #s - #A) *
            if insert i ((s ∪ A).sup id) = T then 1 else 0) := by
    intro s hs
    rw [mem_powerset] at hs
    rw [← mul_sum, ← mul_sum, ← mul_add]
    rcases lt_or_ge #s 2 with hs2 | hs2
    · simp [bsWeight_of_lt_two hs2]
    congr 1
    have hsp : s ⊆ π.parts := hs.trans hOp
    have his : {i} ∉ s := fun h ↦ hiO (hs h)
    have hcard := card_parts_merge hsp hs2
    have hsO := card_le_card hs
    rw [hcardO] at hsO
    rw [ih (merge π s) (by omega) (by omega)
      (part_merge_of_notMem hsp hmem his) T]
    have hC : s.sup id ≠ {i} := by
      intro h
      obtain ⟨B, hB⟩ := card_pos.1 (show 0 < #s by omega)
      have := insert_sup_ne_singleton hmem hs ⟨B, hB⟩
      apply this
      rw [h]
      simp
    have hCO : s.sup id ∉ (π.parts.erase {i}) \ s :=
      fun h ↦ Finpartition.sup_notMem_parts hsp hs2 ((mem_sdiff.1 h).1 |> mem_of_mem_erase)
    have herase : (merge π s).parts.erase {i} =
        insert (s.sup id) ((π.parts.erase {i}) \ s) := by
      rw [parts_merge hsp (card_pos.1 (by omega)), erase_insert_of_ne hC,
        erase_sdiff_comm]
    rw [herase, sum_powerset_insert hCO]
    have hb' : #(merge π s).parts - 1 = #π.parts - 1 + 1 - #s := by omega
    congr 1
    · refine sum_congr rfl fun A _ ↦ ?_
      rw [hb']
    · refine sum_congr rfl fun A hA ↦ ?_
      rw [mem_powerset] at hA
      have hsup : (insert (s.sup id) A).sup id = (s ∪ A).sup id := by
        rw [sup_insert, sup_union]
        rfl
      rw [card_insert_of_notMem fun h ↦ hCO (hA h), hb', hsup]
      congr 2
      omega
  rw [sum_congr rfl hfirst, sum_add_distrib, sum_powerset_sum_powerset_sdiff]
  have hG : ∀ s ∈ (π.parts.erase {i}).powerset, ∀ A ∈ ((π.parts.erase {i}) \ s).powerset,
      bsWeight (#π.parts - 1) #s * (cladeWeight (#A + 1) (#π.parts - 1 - #s - #A) *
        if insert i ((s ∪ A).sup id) = T then 1 else 0) =
      bsWeight (#π.parts - 1) #s * (cladeWeight (#(s ∪ A) - #s + 1) (#π.parts - 1 - #(s ∪ A)) *
        if insert i ((s ∪ A).sup id) = T then 1 else 0) := by
    intro s _ A hA
    rw [mem_powerset, subset_sdiff] at hA
    rw [card_union_of_disjoint hA.2.symm, Nat.add_sub_cancel_left, Nat.sub_sub]
  rw [sum_congr rfl fun s hs ↦ sum_congr rfl (hG s hs), sum_powerset_sum_powerset_union
    (G := fun s B ↦ bsWeight (#π.parts - 1) #s * (cladeWeight (#B - #s + 1) (#π.parts - 1 - #B) *
      if insert i (B.sup id) = T then 1 else 0)), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [mem_powerset] at hA
  have hAm : #A ≤ #π.parts - 1 := hcardO ▸ card_le_card hA
  simp_rw [← mul_assoc]
  rw [← sum_mul, ← sum_mul, ← add_mul, ← add_mul]
  congr 1
  have hm : #π.parts - 1 = #A + (#π.parts - 1 - #A) := by omega
  have hrec := cladeWeight_rec (a := #A) (r := #π.parts - 1 - #A) (by omega)
  rw [← hm] at hrec
  rw [hrec, sum_powerset_apply_card (fun k ↦ bsWeight (#π.parts - 1) k *
      cladeWeight #A (#π.parts - 1 + 1 - k - #A)),
    sum_powerset_apply_card (fun k ↦ bsWeight (#π.parts - 1) k *
      cladeWeight (#A - k + 1) (#π.parts - 1 - #A)),
    card_sdiff_of_subset hA, hcardO]
  have h1 : ∀ k ∈ range (#π.parts - 1 - #A + 1),
      ((#π.parts - 1 - #A).choose k) • (bsWeight (#π.parts - 1) k *
        cladeWeight #A (#π.parts - 1 + 1 - k - #A)) =
      ((#π.parts - 1 - #A).choose k : ℝ) * bsWeight (#π.parts - 1) k *
        cladeWeight #A (#π.parts - 1 - #A + 1 - k) := by
    intro k hk
    rw [mem_range] at hk
    rw [nsmul_eq_mul, mul_assoc, show #π.parts - 1 + 1 - k - #A = #π.parts - 1 - #A + 1 - k by
      omega]
  have h2 : ∀ k ∈ range (#A + 1),
      ((#A).choose k) • (bsWeight (#π.parts - 1) k *
        cladeWeight (#A - k + 1) (#π.parts - 1 - #A)) =
      ((#A).choose k : ℝ) * bsWeight (#π.parts - 1) k *
        cladeWeight (#A + 1 - k) (#π.parts - 1 - #A) := by
    intro k hk
    rw [mem_range] at hk
    rw [nsmul_eq_mul, mul_assoc, show #A - k + 1 = #A + 1 - k by omega]
  rw [sum_congr rfl h1, sum_congr rfl h2]
  ring

/-- Starting from singletons, the minimal clade of `i` together with `a` other individuals has
`a + 1` elements. -/
private lemma card_insert_sup_bot {i : Fin n} {A : Finset (Finset (Fin n))}
    (hA : A ⊆ (⊥ : SamplePartition n).parts.erase {i}) : #(insert i (A.sup id)) = #A + 1 := by
  have hdisj : (A : Set (Finset (Fin n))).PairwiseDisjoint id :=
    (⊥ : SamplePartition n).disjoint.subset (fun B hB ↦ mem_of_mem_erase (hA hB))
  have hsing : ∀ B ∈ A, ∃ j, j ≠ i ∧ B = {j} := by
    intro B hB
    have := hA hB
    rw [mem_erase, Finpartition.parts_bot, mem_map] at this
    obtain ⟨hne, j, -, rfl⟩ := this
    exact ⟨j, fun h ↦ hne (by simp [h]), rfl⟩
  have hi : i ∉ A.sup id := by
    rw [mem_sup]
    rintro ⟨B, hB, hiB⟩
    obtain ⟨j, hji, rfl⟩ := hsing B hB
    exact hji (mem_singleton.1 hiB).symm
  rw [card_insert_of_notMem hi, sup_eq_biUnion, card_biUnion hdisj]
  congr 1
  rw [card_eq_sum_ones]
  refine sum_congr rfl fun B hB ↦ ?_
  obtain ⟨j, -, rfl⟩ := hsing B hB
  rfl

/-- Along the jump chain of the Bolthausen–Sznitman `n`-coalescent (`n ≥ 2`) from the partition
into singletons, the minimal clade of `i` has `j + 1` elements, where `j` has the law of the
size of a uniformly chosen table of the standard Chinese restaurant process on `n - 1`
customers. -/
private lemma map_ctmcJumpPath_card_minimalClade {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (ctmcJumpPath (isRateMatrix_rateMatrix volume n) (n - 1) ⊥).map
        (fun ps ↦ #(minimalClade i ps)) =
      (uniformTableSize 1 one_pos (n - 1)).map (· + 1) := by
  have hbot : #(⊥ : SamplePartition n).parts = n := by
    rw [Finpartition.card_bot, card_univ, Fintype.card_fin]
  have hmem : {i} ∈ (⊥ : SamplePartition n).parts := by
    rw [Finpartition.parts_bot]
    exact mem_map_of_mem _ (mem_univ i)
  have hpart : (⊥ : SamplePartition n).part i = {i} :=
    Finpartition.part_eq_of_mem _ hmem (mem_singleton_self i)
  have hO : #((⊥ : SamplePartition n).parts.erase {i}) = n - 1 := by
    rw [card_erase_of_mem hmem, hbot]
  ext c
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  have hcomp : (fun ps : List (SamplePartition n) ↦ #(minimalClade i ps)) =
      Finset.card ∘ minimalClade i := rfl
  rw [hcomp, ← PMF.map_comp, PMF.toReal_map_apply_of_fintype]
  simp_rw [toReal_cladeLaw i (n - 1) ⊥ (by omega) (by omega) hpart, hbot, sum_mul]
  rw [sum_comm]
  have hinner : ∀ A ∈ ((⊥ : SamplePartition n).parts.erase {i}).powerset,
      ∑ T : Finset (Fin n), cladeWeight #A (n - 1 - #A) *
        (if insert i (A.sup id) = T then 1 else 0) * (if #T = c then 1 else 0) =
      cladeWeight #A (n - 1 - #A) * if #A + 1 = c then 1 else 0 := by
    intro A hA
    rw [mem_powerset] at hA
    simp_rw [mul_assoc, ← mul_sum, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left (mem_univ _), card_insert_sup_bot hA]
  rw [sum_congr rfl hinner, sum_powerset_apply_card
    (fun a ↦ cladeWeight a (n - 1 - a) * if a + 1 = c then 1 else 0), hO]
  simp_rw [nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  rcases c with _ | j
  · simp only [Nat.add_one_ne_zero, ite_false, sum_const_zero]
    rw [PMF.map_apply, eq_comm, ENNReal.toReal_eq_zero_iff]
    exact Or.inl (tsum_eq_zero_iff.2 fun a ↦ ite_eq_right (by omega))
  have hR : ((uniformTableSize 1 one_pos (n - 1)).map (· + 1) (j + 1)).toReal =
      (uniformTableSize 1 one_pos (n - 1) j).toReal := by
    rw [PMF.map_apply, tsum_eq_single j (fun a ha ↦ ?_), ite_eq_left rfl]
    exact ite_eq_right (by omega)
  rw [hR]
  simp_rw [add_left_inj]
  rw [sum_ite_eq']
  split_ifs with hj
  · rw [mem_range] at hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [uniformTableSize_one_apply_eq_zero (by omega) (Or.inl rfl)]
      simp [cladeWeight]
    rw [uniformTableSize_one_apply hj0 (by omega), cladeWeight, ite_eq_right (by omega),
      show j + (n - 1 - j) = n - 1 by omega]
    have hc := Nat.choose_mul_factorial_mul_factorial (show j ≤ n - 1 by omega)
    have hc' : ((n - 1).choose j : ℝ) * j.factorial * (n - 1 - j).factorial =
      (n - 1).factorial := by exact_mod_cast hc
    have hjf : (j : ℝ) * (j - 1).factorial = j.factorial := by
      exact_mod_cast Nat.mul_factorial_pred (show j ≠ 0 by omega)
    have hf : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
    have hj' : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
    have hch : ((n - 1).choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [← hc', ← hjf]
    field_simp
  · rw [mem_range, not_lt] at hj
    rw [uniformTableSize_one_apply_eq_zero (by omega) (Or.inr (by omega)), ENNReal.toReal_zero]

/-! ### Main results: the law -/

/-- **Minimal clade size of one individual** in the Bolthausen–Sznitman `n`-coalescent
(`n ≥ 2`): the minimal clade size of `i` is `j + 1`, where `j` has the law of the size of a
uniformly chosen table of the standard Chinese restaurant process with `n - 1` customers. -/
theorem map_inputMeasure_minimalCladeSize {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (inputMeasure volume n).map (minimalCladeSize i) =
      ((uniformTableSize 1 one_pos (n - 1)).map (· + 1)).toMeasure := by
  rw [← map_ctmcJumpPath_card_minimalClade hn i]
  exact map_ctmcInputMeasure_comp_ctmcJumpPrefix _ (n - 1) ⊥ fun ps ↦ #(minimalClade i ps)

/-- The probability space of the minimal clade size `X_n` of the Λ-`n`-coalescent: an
individual `I` drawn uniformly from the sample `Fin n` (`PMF.uniformFintype`) and,
independently, the steps driving the coalescent (`LambdaPartitionCoalescent.inputMeasure`).
The minimal clade size `X_n` is `minimalCladeSize I ω`. -/
def individualMeasure (Λ : Measure unitInterval) [IsFiniteMeasure Λ] (n : ℕ) [NeZero n] :
    Measure (Fin n × (ℕ → (SamplePartition n → SamplePartition n) × ℝ)) :=
  (PMF.uniformFintype (Fin n)).toMeasure.prod (inputMeasure Λ n)

/-- `individualMeasure Λ n` is a probability measure. -/
instance (Λ : Measure unitInterval) [IsFiniteMeasure Λ] (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (individualMeasure Λ n) := by
  unfold individualMeasure
  infer_instance

/-- The minimal clade size `minimalCladeSize I ω` is a measurable function of the individual `I`
and the steps `ω`. -/
theorem measurable_minimalCladeSize_prod (n : ℕ) :
    Measurable fun p : Fin n × (ℕ → (SamplePartition n → SamplePartition n) × ℝ) ↦
      minimalCladeSize p.1 p.2 :=
  measurable_from_prod_countable_right fun i ↦ measurable_minimalCladeSize i

/-- **The minimal clade size of the Bolthausen–Sznitman coalescent is a uniform Chinese restaurant
table** (Freund–Siri-Jégousse 2014, Theorem 1; preprint Theorem 2.2): for `n ≥ 2`, the minimal clade
size `X_n` of a uniformly chosen individual is `j + 1`, where `j` has the law of the size of a
uniformly chosen table of the standard Chinese restaurant process with `n - 1` customers. -/
theorem map_individualMeasure_minimalCladeSize {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (individualMeasure volume n).map (fun p ↦ minimalCladeSize p.1 p.2) =
      ((uniformTableSize 1 one_pos (n - 1)).map (· + 1)).toMeasure := by
  ext t ht
  rw [Measure.map_apply (measurable_minimalCladeSize_prod n) ht, individualMeasure,
    Measure.prod_apply (measurable_minimalCladeSize_prod n ht)]
  have h : ∀ i : Fin n, inputMeasure volume n
      (Prod.mk i ⁻¹' ((fun p ↦ minimalCladeSize p.1 p.2) ⁻¹' t)) =
      ((uniformTableSize 1 one_pos (n - 1)).map (· + 1)).toMeasure t := fun i ↦ by
    rw [← map_inputMeasure_minimalCladeSize hn i,
      Measure.map_apply (measurable_minimalCladeSize i) ht]
    rfl
  simp_rw [h, lintegral_const, measure_univ, mul_one]

/-- In the Bolthausen–Sznitman `n`-coalescent (`n ≥ 2`), the minimal clade size takes values in
`{2, …, n}`. -/
private lemma toMeasure_compl_Icc {n : ℕ} (hn : 2 ≤ n) :
    ((uniformTableSize 1 one_pos (n - 1)).map (· + 1)).toMeasure (Set.Icc 2 n)ᶜ = 0 := by
  refine (PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete).2
    (Set.disjoint_left.2 fun k hk hk' ↦ hk' ?_)
  rw [PMF.support_map] at hk
  obtain ⟨j, hj, rfl⟩ := hk
  rw [PMF.mem_support_iff] at hj
  by_contra h
  refine hj (uniformTableSize_one_apply_eq_zero (by omega) ?_)
  simp only [Set.mem_Icc, not_and_or, not_le] at h
  omega

private lemma map_sub_one (n : ℕ) :
    (((uniformTableSize 1 one_pos (n - 1)).map (· + 1)).toMeasure).map (· - 1) =
      (uniformTableSize 1 one_pos (n - 1)).toMeasure := by
  rw [PMF.toMeasure_map _ (f := (· - 1)) Measurable.of_discrete, PMF.map_comp]
  have : ((· - 1) ∘ (· + 1) : ℕ → ℕ) = id := by
    funext k
    simp
  rw [this, PMF.map_id]

/-! ### Main results: the limit of `log X_n / log n` -/

private lemma harmonic_cast_mono {a b : ℕ} (h : a ≤ b) : (harmonic a : ℝ) ≤ harmonic b := by
  simp only [harmonic]
  push_cast
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ ↦ by positivity

private lemma harmonic_cast_nonneg (a : ℕ) : 0 ≤ (harmonic a : ℝ) := by
  simp only [harmonic]
  push_cast
  exact sum_nonneg fun _ _ ↦ by positivity

/-- `e_r ≥ 1 / (H_r + 1)`, since `E[K_r] = H_r` and `t ↦ 1 / t` is convex. -/
private lemma inv_harmonic_add_one_le (r : ℕ) : ((harmonic r : ℝ) + 1)⁻¹ ≤ e r := by
  have hsum : ∑ π : Finpartition (univ : Finset (Fin r)), (crp 1 one_pos r π).toReal = 1 := by
    have h := (crp 1 one_pos r).tsum_coe
    rw [tsum_fintype] at h
    rw [← ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, h, ENNReal.toReal_one]
  have hK : ∑ π : Finpartition (univ : Finset (Fin r)), (crp 1 one_pos r π).toReal * #π.parts =
      harmonic r := by
    rw [sum_crp_toReal_mul_card_parts one_pos r, harmonic]
    push_cast
    refine sum_congr rfl fun i _ ↦ ?_
    rw [one_div, add_comm]
  have ha : 0 < (harmonic r : ℝ) + 1 := by linarith [harmonic_cast_nonneg r]
  set a := (harmonic r : ℝ) + 1 with ha_def
  have hterm : ∀ π : Finpartition (univ : Finset (Fin r)),
      (crp 1 one_pos r π).toReal * (2 / a - ((#π.parts : ℝ) + 1) / a ^ 2) ≤
        (crp 1 one_pos r π).toReal / (#π.parts + 1) := by
    intro π
    rw [div_eq_mul_inv _ ((#π.parts : ℝ) + 1)]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have ht : 0 < (#π.parts : ℝ) + 1 := by positivity
    have : ((#π.parts : ℝ) + 1)⁻¹ - (2 / a - ((#π.parts : ℝ) + 1) / a ^ 2) =
        (a - ((#π.parts : ℝ) + 1)) ^ 2 / (((#π.parts : ℝ) + 1) * a ^ 2) := by
      field_simp
      ring
    have h0 : 0 ≤ (a - ((#π.parts : ℝ) + 1)) ^ 2 / (((#π.parts : ℝ) + 1) * a ^ 2) := by
      positivity
    linarith
  have hlow := sum_le_sum fun π (_ : π ∈ univ) ↦ hterm π
  simp_rw [mul_sub, mul_div_assoc', mul_add, mul_one] at hlow
  rw [sum_sub_distrib, ← sum_div, ← sum_div, sum_add_distrib, ← sum_mul, hsum, hK] at hlow
  rw [meanInvTablesAddOne]
  refine le_trans (le_of_eq ?_) hlow
  rw [← ha_def]
  field_simp
  ring

/-- The law of `X_n` in the Bolthausen–Sznitman `n`-coalescent, for `n ≥ 2`
(`map_individualMeasure_minimalCladeSize`). -/
private def cladeSizeLaw (n : ℕ) : PMF ℕ := (uniformTableSize 1 one_pos (n - 1)).map (· + 1)

/-- The law of `log X_n / log n` in the Bolthausen–Sznitman `n`-coalescent, for `n ≥ 2`. -/
private def logRatioLaw (n : ℕ) : Measure ℝ :=
  (cladeSizeLaw n).toMeasure.map fun k : ℕ ↦ Real.log k / Real.log n

private instance (n : ℕ) : IsProbabilityMeasure (logRatioLaw n) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).2 inferInstance

/-- For `n ≥ 2` and `x ∈ (0, 1)`, the cdf of `log X_n / log n` at `x` is
`∑_{j = 1}^{L} e_{n - 1 - j} / j` with `L = ⌊n^x⌋ - 1`. -/
private lemma cdf_logRatioLaw {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (logRatioLaw n) x =
      ∑ j ∈ Icc 1 (⌊(n : ℝ) ^ x⌋₊ - 1), e (n - 1 - j) / j := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hL : ⌊(n : ℝ) ^ x⌋₊ - 1 ≤ n - 1 := by
    have : ⌊(n : ℝ) ^ x⌋₊ ≤ n := by
      refine Nat.floor_le_of_le ?_
      calc (n : ℝ) ^ x ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) hx.2.le
        _ = n := Real.rpow_one _
    omega
  rw [cdf_eq_real, logRatioLaw, measureReal_def, cladeSizeLaw,
    ← PMF.toMeasure_map _ (f := (· + 1)) Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete measurableSet_Iic,
    PMF.toMeasure_apply _ MeasurableSet.of_discrete]
  rw [tsum_eq_sum (s := Icc 1 (n - 1)) fun j hj ↦ ?_]
  · rw [ENNReal.toReal_sum fun j _ ↦ by
      rw [Set.indicator_apply]
      split_ifs <;> simp [PMF.apply_ne_top]]
    have hcond : ∀ j ∈ Icc 1 (n - 1), ((((fun k : ℕ ↦ Real.log k / Real.log n) ∘ (· + 1)) ⁻¹'
        Set.Iic x).indicator (uniformTableSize 1 one_pos (n - 1)) j).toReal =
        if j ∈ Icc 1 (⌊(n : ℝ) ^ x⌋₊ - 1) then e (n - 1 - j) / j else 0 := by
      intro j hj
      rw [mem_Icc] at hj
      have hiff : j ∈ (((fun k : ℕ ↦ Real.log k / Real.log n) ∘ (· + 1)) ⁻¹' Set.Iic x) ↔
          j ∈ Icc 1 (⌊(n : ℝ) ^ x⌋₊ - 1) := by
        simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Iic, mem_Icc]
        rw [div_le_iff₀ hlogn, Nat.cast_add, Nat.cast_one]
        have hj1 : (0 : ℝ) < j + 1 := by positivity
        rw [← Real.log_rpow hn0, Real.log_le_log_iff hj1 (by positivity)]
        constructor
        · intro h
          refine ⟨hj.1, ?_⟩
          have : j + 1 ≤ ⌊(n : ℝ) ^ x⌋₊ := Nat.le_floor (by exact_mod_cast h)
          omega
        · rintro ⟨-, h⟩
          have h' : j + 1 ≤ ⌊(n : ℝ) ^ x⌋₊ := by
            have : 1 ≤ ⌊(n : ℝ) ^ x⌋₊ := by
              rw [Nat.one_le_floor_iff]
              exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) hx.1.le
            omega
          calc ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
            _ ≤ (n : ℝ) ^ x := (Nat.le_floor_iff (by positivity)).1 h'
      by_cases hmem : j ∈ Icc 1 (⌊(n : ℝ) ^ x⌋₊ - 1)
      · rw [Set.indicator_of_mem (hiff.2 hmem), ite_eq_left hmem,
          uniformTableSize_one_apply hj.1 hj.2]
      · rw [Set.indicator_of_notMem (fun h ↦ hmem (hiff.1 h)), ite_eq_right hmem,
          ENNReal.toReal_zero]
    rw [sum_congr rfl hcond, ← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_Icc]
    omega
  · rw [Set.indicator_apply]
    split_ifs
    · exact uniformTableSize_one_apply_eq_zero (by omega) (by
        simp only [mem_Icc, not_and_or, not_le] at hj
        omega)
    · rfl

private lemma sum_Icc_one_div_eq_harmonic (L : ℕ) : ∑ j ∈ Icc 1 L, (1 : ℝ) / j = harmonic L := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp_rw [one_div]

/-- The cdf of `log X_n / log n` at a point of `(0, 1)` lies between `H_L / (H_m + 1)` and
`(H_L + 1) / (H_m + 1)`, with `m = n - 1`, `L ≤ m` as in `cdf_logRatioLaw` and `H_k` the
harmonic numbers. -/
private lemma harmonic_div_le_sum {m L : ℕ} (hm : 1 ≤ m) (hL : L ≤ m) :
    (harmonic L : ℝ) / ((harmonic m : ℝ) + 1) ≤ ∑ j ∈ Icc 1 L, e (m - j) / j ∧
      ∑ j ∈ Icc 1 L, e (m - j) / j ≤ ((harmonic L : ℝ) + 1) / ((harmonic m : ℝ) + 1) := by
  have hHm : 0 < (harmonic m : ℝ) + 1 := by linarith [harmonic_cast_nonneg m]
  have hterm : ∀ j ∈ Icc 1 m, (1 : ℝ) / j / ((harmonic m : ℝ) + 1) ≤ e (m - j) / j := by
    intro j hj
    rw [mem_Icc] at hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    rw [div_right_comm]
    refine div_le_div_of_nonneg_right ?_ hj0.le
    calc 1 / ((harmonic m : ℝ) + 1) ≤ ((harmonic (m - j) : ℝ) + 1)⁻¹ := by
          rw [one_div]
          gcongr
          · linarith [harmonic_cast_nonneg (m - j)]
          · exact_mod_cast harmonic_cast_mono (show m - j ≤ m by omega)
      _ ≤ e (m - j) := inv_harmonic_add_one_le _
  have hsub : Icc 1 L ⊆ Icc 1 m := Icc_subset_Icc le_rfl hL
  constructor
  · rw [← sum_Icc_one_div_eq_harmonic, sum_div]
    exact sum_le_sum fun j hj ↦ hterm j (hsub hj)
  · have htot := sum_meanInvTablesAddOne_div hm
    have hsplit : ∀ f : ℕ → ℝ, ∑ j ∈ Icc 1 m, f j = ∑ j ∈ Icc 1 L, f j + ∑ j ∈ Ioc L m, f j := by
      intro f
      rw [show (Icc 1 m) = Ioc 0 m by rw [show (1 : ℕ) = 0 + 1 from rfl, Icc_add_one_left_eq_Ioc],
        show (Icc 1 L) = Ioc 0 L by rw [show (1 : ℕ) = 0 + 1 from rfl, Icc_add_one_left_eq_Ioc],
        sum_Ioc_consecutive _ (Nat.zero_le L) hL]
    have hHmL : ((harmonic m : ℝ) - harmonic L) / ((harmonic m : ℝ) + 1) ≤
        ∑ j ∈ Ioc L m, e (m - j) / j := by
      have h1 := hsplit fun j ↦ (1 : ℝ) / j
      rw [sum_Icc_one_div_eq_harmonic, sum_Icc_one_div_eq_harmonic] at h1
      rw [show (harmonic m : ℝ) - harmonic L = ∑ j ∈ Ioc L m, (1 : ℝ) / j by linarith, sum_div]
      refine sum_le_sum fun j hj ↦ hterm j ?_
      simp only [mem_Ioc, mem_Icc] at hj ⊢
      omega
    rw [hsplit] at htot
    have : ((harmonic L : ℝ) + 1) / ((harmonic m : ℝ) + 1) =
        1 - ((harmonic m : ℝ) - harmonic L) / ((harmonic m : ℝ) + 1) := by
      field_simp
      ring
    rw [this]
    linarith

private lemma tendsto_affine_div (x b c : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ (x * t + b) / (t + c)) Filter.atTop (nhds x) := by
  have h : Filter.Tendsto (fun t : ℝ ↦ x + (b - x * c) / (t + c)) Filter.atTop (nhds x) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ c Filter.tendsto_id))
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (-c)] with t ht
  have : t + c ≠ 0 := by linarith
  field_simp
  ring

/-- `P(log X_n / log n ≤ x) → x` for `x ∈ (0, 1)`. -/
private lemma tendsto_cdf_logRatioLaw {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun n ↦ cdf (logRatioLaw n) x) Filter.atTop (nhds x) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo := (tendsto_affine_div x (-Real.log 2) 2).comp hlog
  have hhi := (tendsto_affine_div x 2 1).comp hlog
  have key : ∀ n : ℕ, 2 ≤ n →
      (Real.log n ≤ (harmonic (n - 1) : ℝ) ∧ (harmonic (n - 1) : ℝ) + 1 ≤ Real.log n + 2) ∧
      (x * Real.log n - Real.log 2 ≤ harmonic (⌊(n : ℝ) ^ x⌋₊ - 1) ∧
        (harmonic (⌊(n : ℝ) ^ x⌋₊ - 1) : ℝ) ≤ 1 + x * Real.log n) ∧
      ⌊(n : ℝ) ^ x⌋₊ - 1 ≤ n - 1 := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hy1 : (1 : ℝ) ≤ (n : ℝ) ^ x := Real.one_le_rpow hn1 hx.1.le
    have hfl1 : 1 ≤ ⌊(n : ℝ) ^ x⌋₊ := Nat.one_le_floor_iff _ |>.2 hy1
    have hfle : (⌊(n : ℝ) ^ x⌋₊ : ℝ) ≤ (n : ℝ) ^ x := Nat.floor_le (by positivity)
    have hyn : (n : ℝ) ^ x ≤ n := by
      calc (n : ℝ) ^ x ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hx.2.le
        _ = n := Real.rpow_one _
    have hfln : ⌊(n : ℝ) ^ x⌋₊ ≤ n := by exact_mod_cast hfle.trans hyn
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by omega⟩
    · have := log_add_one_le_harmonic (n - 1)
      rw [Nat.sub_add_cancel (by omega)] at this
      linarith
    · have := harmonic_le_one_add_log (n - 1)
      have hlog : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log n := by
        refine Real.log_le_log (by exact_mod_cast (show 0 < n - 1 by omega)) ?_
        exact_mod_cast Nat.sub_le n 1
      linarith
    · have h1 := log_add_one_le_harmonic (⌊(n : ℝ) ^ x⌋₊ - 1)
      rw [Nat.sub_add_cancel hfl1] at h1
      have hhalf : (n : ℝ) ^ x / 2 ≤ ⌊(n : ℝ) ^ x⌋₊ := by
        have := Nat.lt_floor_add_one ((n : ℝ) ^ x)
        have : (1 : ℝ) ≤ ⌊(n : ℝ) ^ x⌋₊ := by exact_mod_cast hfl1
        linarith
      have h2 : Real.log ((n : ℝ) ^ x / 2) ≤ Real.log ⌊(n : ℝ) ^ x⌋₊ :=
        Real.log_le_log (by positivity) hhalf
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hn0] at h2
      linarith
    · have h1 := harmonic_le_one_add_log (⌊(n : ℝ) ^ x⌋₊ - 1)
      have h2 : Real.log ((⌊(n : ℝ) ^ x⌋₊ - 1 : ℕ) : ℝ) ≤ x * Real.log n := by
        rcases Nat.eq_zero_or_pos (⌊(n : ℝ) ^ x⌋₊ - 1) with h0 | hpos
        · rw [h0, Nat.cast_zero, Real.log_zero]
          exact mul_nonneg hx.1.le hlogn
        · rw [← Real.log_rpow hn0]
          refine Real.log_le_log (by exact_mod_cast hpos) ?_
          calc ((⌊(n : ℝ) ^ x⌋₊ - 1 : ℕ) : ℝ) ≤ ⌊(n : ℝ) ^ x⌋₊ := by
                exact_mod_cast Nat.sub_le _ 1
            _ ≤ (n : ℝ) ^ x := hfle
      linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · have hev : ∀ᶠ n : ℕ in Filter.atTop, Real.log 2 ≤ x * Real.log n :=
      (hlog.const_mul_atTop hx.1).eventually_ge_atTop _
    filter_upwards [hev, Filter.eventually_ge_atTop 2] with n hn hn2
    obtain ⟨⟨hm1, hm2⟩, ⟨hL1, -⟩, hL⟩ := key n hn2
    have hb := (harmonic_div_le_sum (m := n - 1) (by omega) hL).1
    rw [← cdf_logRatioLaw hn2 hx] at hb
    refine le_trans ?_ hb
    simp only [Function.comp_apply]
    have hpos : 0 < (harmonic (n - 1) : ℝ) + 1 := by linarith [harmonic_cast_nonneg (n - 1)]
    calc (x * Real.log n + -Real.log 2) / (Real.log n + 2)
        ≤ (x * Real.log n - Real.log 2) / ((harmonic (n - 1) : ℝ) + 1) := by
          rw [← sub_eq_add_neg]
          exact div_le_div_of_nonneg_left (by linarith) hpos hm2
      _ ≤ _ := div_le_div_of_nonneg_right hL1 hpos.le
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
    obtain ⟨⟨hm1, -⟩, ⟨-, hL2⟩, hL⟩ := key n hn2
    have hb := (harmonic_div_le_sum (m := n - 1) (by omega) hL).2
    rw [← cdf_logRatioLaw hn2 hx] at hb
    refine hb.trans ?_
    simp only [Function.comp_apply]
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    calc ((harmonic (⌊(n : ℝ) ^ x⌋₊ - 1) : ℝ) + 1) / ((harmonic (n - 1) : ℝ) + 1)
        ≤ (x * Real.log n + 2) / ((harmonic (n - 1) : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by linarith) (by linarith [harmonic_cast_nonneg (n - 1)])
      _ ≤ _ := div_le_div_of_nonneg_left (by nlinarith [hx.1]) (by positivity) (by linarith)

/-- The quantile functions of `log X_n / log n` converge to the identity on `(0, 1)`, the
quantile function of the uniform law. -/
private lemma tendsto_cdfQuantile_logRatioLaw {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun n ↦ cdfQuantile (logRatioLaw n) u) Filter.atTop (nhds u) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set x := max a (u / 2)
    have hx : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_max_of_lt_right (by linarith [hu.1]), max_lt (by linarith [hu.2]) (by linarith [hu.2])⟩
    have hxu : x < u := max_lt ha (by linarith [hu.1])
    filter_upwards [(tendsto_cdf_logRatioLaw hx).eventually_lt_const hxu] with n hn
    have : ¬ cdfQuantile (logRatioLaw n) u ≤ x := by
      rw [cdfQuantile_le_iff _ hu]
      exact not_le.2 hn
    exact lt_of_le_of_lt (le_max_left a (u / 2)) (not_le.1 this)
  · set x := min ((u + b) / 2) ((u + 1) / 2)
    have hux : u < x := lt_min (by linarith) (by linarith [hu.2])
    have hx : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hu.1], lt_of_le_of_lt (min_le_right _ _) (by linarith [hu.2])⟩
    filter_upwards [(tendsto_cdf_logRatioLaw hx).eventually_const_lt hux] with n hn
    have : cdfQuantile (logRatioLaw n) u ≤ x := (cdfQuantile_le_iff _ hu).2 hn.le
    exact lt_of_le_of_lt this (lt_of_le_of_lt (min_le_left _ _) (by linarith))

/-- `log k / log n` under `cladeSizeLaw n` converges in distribution to the uniform law. -/
private lemma tendstoInDistribution_log_cladeSizeLaw :
    TendstoInDistribution (fun (n : ℕ) (k : ℕ) ↦ Real.log k / Real.log n) Filter.atTop
      (fun u : unitInterval ↦ (u : ℝ)) (fun n ↦ (cladeSizeLaw n).toMeasure) volume := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hae : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Filter.Tendsto (fun n ↦ cdfQuantile (logRatioLaw n) u) Filter.atTop (nhds (id u)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact tendsto_cdfQuantile_logRatioLaw hu
  have hT := tendstoInDistribution_of_ae_tendsto
    (fun n ↦ (measurable_cdfQuantile (logRatioLaw n)).aemeasurable) aemeasurable_id hae
  refine ⟨fun n ↦ Measurable.of_discrete.aemeasurable, by fun_prop, ?_⟩
  have h1 : ∀ n, (volume.restrict (Set.Icc (0 : ℝ) 1)).map (cdfQuantile (logRatioLaw n)) =
      (cladeSizeLaw n).toMeasure.map fun k : ℕ ↦ Real.log k / Real.log n :=
    fun n ↦ map_cdfQuantile_restrict_Icc _
  have h2 : (volume.restrict (Set.Icc (0 : ℝ) 1)).map id =
      (volume : Measure unitInterval).map fun u : unitInterval ↦ (u : ℝ) := by
    rw [Measure.map_id, unitInterval.volume_def,
      map_comap_subtype_coe measurableSet_Icc]
  have hlim := hT.tendsto
  have e2 : (⟨(volume.restrict (Set.Icc (0 : ℝ) 1)).map id, inferInstance⟩ :
      ProbabilityMeasure ℝ) =
      ⟨(volume : Measure unitInterval).map fun u : unitInterval ↦ (u : ℝ), inferInstance⟩ :=
    Subtype.ext h2
  rw [e2] at hlim
  exact hlim.congr fun n ↦ Subtype.ext (h1 n)

/-- **The minimal clade size of the Bolthausen–Sznitman coalescent is of order `n ^ U`**
(Freund–Siri-Jégousse 2014, Theorem 1; preprint Theorem 2.2; Goldschmidt–Martin 2005):
`log X_n / log n` converges in distribution, as `n → ∞`, to a uniform random variable on `[0, 1]`.
Here `X_n` is the minimal clade size of a uniformly chosen individual of the Bolthausen–Sznitman
`n`-coalescent, on the probability space `individualMeasure volume n`; the sequence is indexed by
`n + 1`, so that the sample is never empty. The limit is the identity of `unitInterval` under its
Lebesgue measure. -/
theorem tendstoInDistribution_log_minimalCladeSize :
    TendstoInDistribution
      (fun (n : ℕ) (p : Fin (n + 1) × (ℕ → (SamplePartition (n + 1) →
          SamplePartition (n + 1)) × ℝ)) ↦
        Real.log (minimalCladeSize p.1 p.2) / Real.log ((n + 1 : ℕ) : ℝ))
      Filter.atTop (fun u : unitInterval ↦ (u : ℝ)) (fun n ↦ individualMeasure volume (n + 1))
      volume := by
  have hT := tendstoInDistribution_log_cladeSizeLaw
  refine ⟨fun n ↦ ((Measurable.of_discrete :
    Measurable fun k : ℕ ↦ Real.log k / Real.log ((n + 1 : ℕ) : ℝ)).comp
      (measurable_minimalCladeSize_prod (n + 1))).aemeasurable, by fun_prop, ?_⟩
  refine (hT.tendsto.comp (Filter.tendsto_add_atTop_nat 1)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  refine Subtype.ext ?_
  change ((cladeSizeLaw (n + 1)).toMeasure.map fun k : ℕ ↦
      Real.log k / Real.log ((n + 1 : ℕ) : ℝ)) = (individualMeasure volume (n + 1)).map _
  rw [cladeSizeLaw, ← map_individualMeasure_minimalCladeSize (by omega),
    Measure.map_map Measurable.of_discrete (measurable_minimalCladeSize_prod (n + 1))]
  rfl

/-- **Minimal clade size is a uniform Chinese restaurant table** (Freund–Siri-Jégousse 2014,
Theorem 1; Theorem 2.2 of the preprint arXiv:1301.2908v2). Let `X_n` be the minimal clade size of an
individual `I` chosen uniformly from the sample of the Bolthausen–Sznitman `n`-coalescent (`Λ` =
Lebesgue measure on `[0, 1]`), read off the jump chain of the coalescent: `X_n` is
`minimalCladeSize I ω`, on the probability space `individualMeasure volume n`, the size of the block
of `I` in the first of the states `Y 0, …, Y (n - 1)` of the jump chain in which `I` is not alone
(`1` if there is none); along a path that moves by mergers and stays put once no merger can happen,
this is the size of the block of `I` right after the first merger in which `I` takes part. For every
`n ≥ 2`, `X_n` takes values in `{2, …, n}` almost surely (which the preprint's Theorem 2.2 states
and the published Theorem 1 leaves to the law) and `X_n - 1` has the law of the size of a uniformly
chosen table of the standard Chinese restaurant process with `n - 1` customers
(`uniformTableSize 1 one_pos (n - 1)`); and `log X_n / log n` converges in distribution, as `n → ∞`,
to a uniform random variable on `[0, 1]` (the identity of `unitInterval` under its Lebesgue
measure). -/
theorem minimalClade_bolthausenSznitman :
    (∀ (n : ℕ) [NeZero n], 2 ≤ n →
      (∀ᵐ p ∂individualMeasure volume n, minimalCladeSize p.1 p.2 ∈ Set.Icc 2 n) ∧
      (individualMeasure volume n).map (fun p ↦ minimalCladeSize p.1 p.2 - 1) =
        (uniformTableSize 1 one_pos (n - 1)).toMeasure) ∧
    TendstoInDistribution
      (fun (n : ℕ) (p : Fin (n + 1) × (ℕ → (SamplePartition (n + 1) →
          SamplePartition (n + 1)) × ℝ)) ↦
        Real.log (minimalCladeSize p.1 p.2) / Real.log ((n + 1 : ℕ) : ℝ))
      Filter.atTop (fun u : unitInterval ↦ (u : ℝ)) (fun n ↦ individualMeasure volume (n + 1))
      volume := by
  refine ⟨fun n _ hn ↦ ⟨?_, ?_⟩, tendstoInDistribution_log_minimalCladeSize⟩
  · rw [ae_iff]
    change individualMeasure volume n
      ((fun p ↦ minimalCladeSize p.1 p.2) ⁻¹' (Set.Icc 2 n)ᶜ) = 0
    rw [← Measure.map_apply (measurable_minimalCladeSize_prod n) MeasurableSet.of_discrete,
      map_individualMeasure_minimalCladeSize hn, toMeasure_compl_Icc hn]
  · rw [← map_sub_one n, ← map_individualMeasure_minimalCladeSize hn,
      Measure.map_map Measurable.of_discrete (measurable_minimalCladeSize_prod n)]
    rfl

end Domains.Biology.PopulationGenetics.Coalescent.MinimalClade
