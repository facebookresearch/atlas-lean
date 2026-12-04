/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PassengerMutationFraction
import MathlibExt.Probability.MarkovChain.ReflectedFirstStep

/-!
# Expected numbers of clonal and subclonal passenger mutations

A tumour or a metastasis grows from one cell. Every cell divides at rate `b` and dies at rate `d`,
with `0 ≤ d < b`, and at each division one of the two daughter cells receives a new neutral
passenger mutation with probability `u`, every mutation being new (infinitely many alleles); write
`δ = d / b`, and condition on non-extinction. In the large-time model of
`Domains.Biology.CancerGenomics.PassengerMutationFraction`, a passenger with a surviving lineage
that arises beside `z ≥ 1` other cells ends at a cell fraction `x` whose law is
`μ_z = fractionLaw z δ` (`eventual_passenger_fraction`), with an atom `δ^z` at one
(`fractionLaw_atom`) and `P(x > α) = (1 - α (1 - δ))^z` for `0 ≤ α < 1` (`fractionLaw_tail`).

Bozic, Gerold and Nowak count the subclonal passengers above `α` by a first-step analysis of the
population size, and the clonal passengers by the same reasoning (Methods, Eqs. (37)–(46)). For
the passengers whose eventual fraction lies in a set `S` (`S = (α, 1)` or `S = {1}`), they take
`u_1 = u (1 - δ) μ_1(S)` and `u_z = u (1 - δ) / (1 + δ) μ_z(S)` for `z ≥ 2` (Eqs. (38)–(39)) as
the probability that such a passenger arises at `z` cells before the population size next
changes, and `p = 1 / (1 + δ)` as the probability that this change is a division. For the
expected number `m_k` of these passengers when the process, conditioned on non-extinction, starts
with `k` cells, they write `m_1 = u_1 + m_2` and `m_k = u_k + p m_{k+1} + (1 - p) m_{k-1}` for
`k ≥ 2` (Eqs. (40)–(41)), with `m_k → 0` as `k → ∞`, and solve these equations for `m_1`
(Eqs. (42)–(44)), their expected number for a tumour grown from one cell. For `k ≥ 2` the
equations use the probabilities `p` and `1 - p` that the process without conditioning next
divides or loses a cell, so, when `δ > 0`, they are not the first-step equations of the process
conditioned on non-extinction, and the theorems below take them as a hypothesis.

`IsFirstStepSolution u δ S m` states these equations and this limit for `m : ℕ → ℝ`, for any set
`S`. For `0 ≤ δ < 1`, when `∑_z μ_z(S)` converges, they have a solution
(`exists_isFirstStepSolution`), and every solution has `m 1 = ∑_{z ≥ 1} u μ_z(S)`
(`IsFirstStepSolution.hasSum`): with the states shifted by one, these are the equations of
`ProbabilityTheory.reflectedFirstStep_eq` and `ProbabilityTheory.exists_reflectedFirstStep`. As
`μ_z((α, 1)) = (1 - α (1 - δ))^z - δ^z` for `0 ≤ α < 1` (`fractionLaw_real_Ioo_one`) and
`μ_z({1}) = δ^z`, geometric series then give the source's expected numbers of subclonal
passengers above `α` and of clonal passengers (Eqs. (45)–(46), and Eqs. (5)–(6) of the Results),
and its allele-frequency form (Eq. (7)).

## Main definitions

* `IsFirstStepSolution u δ S m`: `m` solves the source's first-step equations for the passengers
  whose eventual fraction lies in `S`, and `m k → 0`.

## Main results

* `expected_clonal_subclonal_passengers`: for `0 ≤ d < b`, `δ = d / b` and real `u`, and every set
  `S` such that `∑_z μ_z(S)` converges, the first-step equations have a solution, and every
  solution has `m 1 = ∑_{z ≥ 1} u μ_z(S)`. For `0 < α < 1` this is
  `∑_{z ≥ 1} u ((1 - α (1 - δ))^z - δ^z) = u (1 - α) / ((1 - δ) α)` for the subclonal passengers
  above `α`, and `∑_{z ≥ 1} u δ^z = δ u / (1 - δ)` for the clonal passengers; for `0 < f < 1/4`
  and allele frequencies, half the cell fractions, in `(f, 1/4)`, it is
  `u / (2 (1 - δ)) (1/f - 1/0.25)`; and two pairs `(u, δ)` give the same function of `f` exactly
  when they have the same `u / (1 - δ)`.

## References

* I. Bozic, J. M. Gerold, M. A. Nowak, *Quantifying clonal and subclonal passenger mutations in
  cancer evolution*, PLoS Comput. Biol. 12 (2016), e1004731,
  <https://doi.org/10.1371/journal.pcbi.1004731>: Results, "Expected number of clonal and
  subclonal mutations", Eqs. (5)–(7); Methods, "Expected number of subclonal mutations" and
  "Expected number of clonal mutations", Eqs. (37)–(46).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Domains.Biology.CancerGenomics.ClonalSubclonalPassengers

open Domains.Biology.CancerGenomics.PassengerMutationFraction

/-- **First-step equations for an expected number of passengers** (Bozic, Gerold and Nowak 2016,
Methods, Eqs. (38)–(41)). For real `u` and `δ`, a set `S` of cell fractions and `m : ℕ → ℝ`, let
`μ_z = fractionLaw z δ`, for `0 ≤ δ < 1` the law, in the large-time model, of the eventual cell
fraction of a passenger with a surviving lineage that arose beside `z ≥ 1` other cells
(`PassengerMutationFraction.eventual_passenger_fraction`), and `p = 1 / (1 + δ)`. `m` solves the
first-step equations for the passengers whose eventual fraction lies in `S` when
`m 1 = u (1 - δ) μ_1(S) + m 2`, `m k = u (1 - δ) / (1 + δ) μ_k(S) + p m (k + 1) + (1 - p) m (k - 1)`
for every natural `k ≥ 2`, and `m k → 0` as `k → ∞`; `m 0` does not enter. The source writes
these equations for `S = (α, 1)`, the subclonal passengers above `α`, with `m k` the expected
number of these passengers when the process conditioned on non-extinction starts with `k` cells,
uses the same reasoning for `S = {1}`, the clonal passengers, and takes `m 1` as its expected
number. For `k ≥ 2` the equations use the probabilities `p` and `1 - p` that the process without
conditioning next divides or loses a cell, so, when `δ > 0`, they are not the first-step
equations of the process conditioned on non-extinction. -/
def IsFirstStepSolution (u δ : ℝ) (S : Set ℝ) (m : ℕ → ℝ) : Prop :=
  m 1 = u * (1 - δ) * (fractionLaw 1 δ).real S + m 2 ∧
  (∀ k, 2 ≤ k → m k = u * (1 - δ) / (1 + δ) * (fractionLaw k δ).real S +
      1 / (1 + δ) * m (k + 1) + (1 - 1 / (1 + δ)) * m (k - 1)) ∧
  Tendsto m atTop (𝓝 0)

-- The rewards of the first-step equations, with the states shifted by one: the reward of the
-- state `k` is that of `k + 1` cells.
private noncomputable def shiftedReward (u δ : ℝ) (S : Set ℝ) : ℕ → ℝ :=
  Function.update (fun k ↦ u * (1 - δ) / (1 + δ) * (fractionLaw (k + 1) δ).real S) 0
    (u * (1 - δ) * (fractionLaw 1 δ).real S)

private lemma shiftedReward_zero (u δ : ℝ) (S : Set ℝ) :
    shiftedReward u δ S 0 = u * (1 - δ) * (fractionLaw 1 δ).real S := by
  simp [shiftedReward]

private lemma shiftedReward_succ (u δ : ℝ) (S : Set ℝ) (k : ℕ) :
    shiftedReward u δ S (k + 1) = u * (1 - δ) / (1 + δ) * (fractionLaw (k + 2) δ).real S := by
  simp [shiftedReward]

private lemma summable_shiftedReward (u δ : ℝ) {S : Set ℝ}
    (hS : Summable fun z : ℕ ↦ (fractionLaw (z + 1) δ).real S) :
    Summable (shiftedReward u δ S) :=
  (hS.mul_left (u * (1 - δ) / (1 + δ))).update 0 _

private lemma half_lt_inv {δ : ℝ} (hδ : δ ∈ Ico 0 1) : 1 / 2 < 1 / (1 + δ) :=
  one_div_lt_one_div_of_lt (by linarith [hδ.1]) (by linarith [hδ.2])

-- For `0 ≤ δ < 1`, when `∑_z μ_z(S)` converges, every solution has `m 1 = ∑_{z ≥ 1} u μ_z(S)`
-- (Bozic, Gerold and Nowak 2016, Eqs. (43)–(44)), with `μ_z = fractionLaw z δ`.
theorem IsFirstStepSolution.hasSum {u δ : ℝ} {S : Set ℝ} {m : ℕ → ℝ}
    (h : IsFirstStepSolution u δ S m) (hδ : δ ∈ Ico 0 1)
    (hS : Summable fun z : ℕ ↦ (fractionLaw (z + 1) δ).real S) :
    HasSum (fun z : ℕ ↦ u * (fractionLaw (z + 1) δ).real S) (m 1) := by
  have h1 : 0 < 1 + δ := by linarith [hδ.1]
  have h2 : 0 < 1 - δ := by linarith [hδ.2]
  have key := reflectedFirstStep_eq (half_lt_inv hδ) (summable_shiftedReward u δ hS)
    (m := fun k ↦ m (k + 1)) (by simpa [shiftedReward_zero] using h.1)
    (fun k ↦ by
      have := h.2.1 (k + 2) (by omega)
      simp only [show k + 2 - 1 = k + 1 by omega] at this
      rw [shiftedReward_succ]
      simpa [add_assoc] using this)
    (h.2.2.comp (tendsto_add_atTop_nat 1))
  simp only [shiftedReward_zero, shiftedReward_succ, zero_add] at key
  have hsum := (hS.mul_left u).hasSum
  rw [(hS.mul_left u).tsum_eq_zero_add] at hsum
  simp only [zero_add] at hsum
  convert hsum using 1
  have h1' : 1 + δ ≠ 0 := h1.ne'
  have h2' : 1 - δ ≠ 0 := h2.ne'
  have hp : 1 / (1 + δ) / (2 * (1 / (1 + δ)) - 1) = 1 / (1 - δ) := by
    have : 2 * (1 / (1 + δ)) - 1 = (1 - δ) / (1 + δ) := by
      field_simp
      ring
    rw [this, div_div_div_cancel_right₀ h1']
  have hterm (k : ℕ) : u * (1 - δ) / (1 + δ) * (fractionLaw (k + 2) δ).real S / (1 / (1 + δ)) =
      (1 - δ) * (u * (fractionLaw (k + 1 + 1) δ).real S) := by
    field_simp
  rw [key, hp]
  simp only [hterm, tsum_mul_left]
  field_simp

-- For `0 ≤ δ < 1`, the first-step equations have a solution when `∑_z μ_z(S)` converges.
theorem exists_isFirstStepSolution (u : ℝ) {δ : ℝ} (hδ : δ ∈ Ico 0 1) {S : Set ℝ}
    (hS : Summable fun z : ℕ ↦ (fractionLaw (z + 1) δ).real S) :
    ∃ m, IsFirstStepSolution u δ S m := by
  obtain ⟨m, h0, hk, hm⟩ := exists_reflectedFirstStep (half_lt_inv hδ)
    (summable_shiftedReward u δ hS)
  refine ⟨fun k ↦ m (k - 1), ?_, fun k hk2 ↦ ?_, hm.comp (tendsto_sub_atTop_nat 1)⟩
  · simpa [shiftedReward_zero] using h0
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk2
    have := hk j
    rw [shiftedReward_succ] at this
    simp only [show j + 2 - 1 = j + 1 by omega, show j + 2 + 1 - 1 = j + 2 by omega]
    simpa using this

-- For `0 ≤ δ ≤ 1`, `P(x = 1) = δ^z` and `P(x > 1) = 0`, so `P(x ≥ 1) = δ^z`.
private lemma fractionLaw_real_Ici_one (z : ℕ) {δ : ℝ} (hδ : δ ∈ Icc 0 1) :
    (fractionLaw z δ).real (Ici 1) = δ ^ z := by
  have := isProbabilityMeasure_fractionLaw z hδ
  have hgt : (fractionLaw z δ).real (Ioi 1) = 0 := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, fractionLaw_Iic_one z hδ,
      sub_self]
  rw [← insert_Ioi, insert_eq, measureReal_union (disjoint_singleton_left.2 (lt_irrefl 1))
    measurableSet_Ioi, fractionLaw_atom z hδ.1, hgt, add_zero]

-- For every real `δ`, a point other than one has mass zero.
private lemma fractionLaw_real_singleton (z : ℕ) (δ : ℝ) {a : ℝ} (ha : a ≠ 1) :
    (fractionLaw z δ).real {a} = 0 := by
  have hn : continuousPart z δ {a} = 0 :=
    withDensity_absolutelyContinuous _ _ (by simp)
  simp [measureReal_def, fractionLaw, hn, Measure.dirac_apply', ha.symm]

-- `P(a < x < 1) = (1 - a(1 - δ))^z - δ^z` for `0 ≤ δ ≤ 1` and `0 ≤ a < 1`.
theorem fractionLaw_real_Ioo_one (z : ℕ) {δ a : ℝ} (hδ : δ ∈ Icc 0 1) (ha : a ∈ Ico 0 1) :
    (fractionLaw z δ).real (Ioo a 1) = (1 - a * (1 - δ)) ^ z - δ ^ z := by
  have := isProbabilityMeasure_fractionLaw z hδ
  rw [← Ioi_sdiff_Ici, measureReal_sdiff (Ici_subset_Ioi.2 ha.2) measurableSet_Ici,
    fractionLaw_tail z hδ ha, fractionLaw_real_Ici_one z hδ]

-- `P(a < x < c) = (1 - a(1 - δ))^z - (1 - c(1 - δ))^z` for `0 ≤ δ ≤ 1` and `0 ≤ a < c < 1`.
theorem fractionLaw_real_Ioo (z : ℕ) {δ a c : ℝ} (hδ : δ ∈ Icc 0 1) (ha : 0 ≤ a) (hac : a < c)
    (hc : c < 1) :
    (fractionLaw z δ).real (Ioo a c) = (1 - a * (1 - δ)) ^ z - (1 - c * (1 - δ)) ^ z := by
  have := isProbabilityMeasure_fractionLaw z hδ
  have hge : (fractionLaw z δ).real (Ici c) = (1 - c * (1 - δ)) ^ z := by
    rw [← insert_Ioi, insert_eq, measureReal_union (disjoint_singleton_left.2 (lt_irrefl c))
      measurableSet_Ioi, fractionLaw_real_singleton z δ hc.ne,
      fractionLaw_tail z hδ ⟨ha.trans hac.le, hc⟩, zero_add]
  rw [← Ioi_sdiff_Ici, measureReal_sdiff (Ici_subset_Ioi.2 hac) measurableSet_Ici,
    fractionLaw_tail z hδ ⟨ha, hac.trans hc⟩, hge]

-- For `0 ≤ x < 1`, `∑_{z ≥ 1} x^z = x / (1 - x)`.
private lemma hasSum_pow_succ {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    HasSum (fun z : ℕ ↦ x ^ (z + 1)) (x / (1 - x)) := by
  simpa [pow_succ', div_eq_mul_inv] using (hasSum_geometric_of_lt_one h0 h1).mul_left x

-- `1 - a(1 - δ) ∈ [0, 1)` for `0 ≤ δ < 1` and `0 < a ≤ 1`.
private lemma base_mem {δ a : ℝ} (hδ : δ ∈ Ico 0 1) (ha : a ∈ Ioc 0 1) :
    1 - a * (1 - δ) ∈ Ico 0 1 := by
  have h := mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr hδ.2.le)
  exact ⟨by linarith [hδ.1], sub_lt_self _ (mul_pos ha.1 (sub_pos.mpr hδ.2))⟩

private lemma summable_base_pow {δ a : ℝ} (hδ : δ ∈ Ico 0 1) (ha : a ∈ Ioc 0 1) :
    Summable fun z : ℕ ↦ (1 - a * (1 - δ)) ^ (z + 1) :=
  (hasSum_pow_succ (base_mem hδ ha).1 (base_mem hδ ha).2).summable

-- **Subclonal series.** `∑_{z ≥ 1} u ((1 - α(1 - δ))^z - δ^z) = u (1 - α) / ((1 - δ) α)` for
-- `0 ≤ δ < 1` and `0 < α < 1` (Eq. (45)).
theorem hasSum_subclonal (u : ℝ) {δ α : ℝ} (hδ : δ ∈ Ico 0 1) (hα : α ∈ Ioo 0 1) :
    HasSum (fun z : ℕ ↦ u * ((1 - α * (1 - δ)) ^ (z + 1) - δ ^ (z + 1)))
      (u * (1 - α) / ((1 - δ) * α)) := by
  have hq := base_mem hδ ⟨hα.1, hα.2.le⟩
  have h := ((hasSum_pow_succ hq.1 hq.2).sub (hasSum_pow_succ hδ.1 hδ.2)).mul_left u
  convert h using 1
  have h1 : 1 - δ ≠ 0 := (sub_pos.mpr hδ.2).ne'
  have h2 : 1 - (1 - α * (1 - δ)) ≠ 0 := by
    rw [sub_sub_cancel]
    exact (mul_pos hα.1 (sub_pos.mpr hδ.2)).ne'
  have h3 : α ≠ 0 := hα.1.ne'
  field_simp
  ring

-- **Clonal series.** `∑_{z ≥ 1} u δ^z = δ u / (1 - δ)` for `0 ≤ δ < 1` (Eq. (46)).
theorem hasSum_clonal (u : ℝ) {δ : ℝ} (hδ : δ ∈ Ico 0 1) :
    HasSum (fun z : ℕ ↦ u * δ ^ (z + 1)) (δ * u / (1 - δ)) := by
  convert (hasSum_pow_succ hδ.1 hδ.2).mul_left u using 1
  ring

-- **Allele-frequency series.** For `0 ≤ δ < 1` and `0 < f < g < 1/2`,
-- `∑_{z ≥ 1} u ((1 - 2f(1 - δ))^z - (1 - 2g(1 - δ))^z) = u / (2 (1 - δ)) (1/f - 1/g)`.
theorem hasSum_alleleFrequency (u : ℝ) {δ f g : ℝ} (hδ : δ ∈ Ico 0 1) (hf : 0 < f) (hfg : f < g)
    (hg : g < 1 / 2) :
    HasSum (fun z : ℕ ↦ u * ((1 - 2 * f * (1 - δ)) ^ (z + 1) - (1 - 2 * g * (1 - δ)) ^ (z + 1)))
      (u / (2 * (1 - δ)) * (1 / f - 1 / g)) := by
  have hq := base_mem (a := 2 * f) hδ ⟨by positivity, by linarith⟩
  have hr := base_mem (a := 2 * g) hδ ⟨by linarith, by linarith⟩
  have h := ((hasSum_pow_succ hq.1 hq.2).sub (hasSum_pow_succ hr.1 hr.2)).mul_left u
  convert h using 1
  have h1 : 1 - δ ≠ 0 := (sub_pos.mpr hδ.2).ne'
  have h2 : f ≠ 0 := hf.ne'
  have h3 : g ≠ 0 := (hf.trans hfg).ne'
  rw [sub_sub_cancel, sub_sub_cancel]
  field_simp
  ring

-- **Identifiability.** For all real `u, u', δ, δ'`, the functions
-- `f ↦ u / (2 (1 - δ)) (1/f - 1/0.25)` and `f ↦ u' / (2 (1 - δ')) (1/f - 1/0.25)` agree on
-- `(0, 1/4)` if and only if `u / (1 - δ) = u' / (1 - δ')`.
theorem alleleFrequencyLaw_eq_iff (u δ u' δ' : ℝ) :
    (∀ f ∈ Ioo (0 : ℝ) (1 / 4),
      u / (2 * (1 - δ)) * (1 / f - 1 / 0.25) = u' / (2 * (1 - δ')) * (1 / f - 1 / 0.25)) ↔
      u / (1 - δ) = u' / (1 - δ') := by
  have hdiv (v ε : ℝ) : v / (2 * (1 - ε)) = v / (1 - ε) / 2 := by
    rw [div_div, mul_comm]
  constructor
  · intro h
    have := h (1 / 8) ⟨by norm_num, by norm_num⟩
    rw [hdiv, hdiv] at this
    norm_num at this
    linarith
  · intro h f _
    rw [hdiv, hdiv, h]

/-- **Expected numbers of clonal and subclonal passenger mutations** (Bozic, Gerold and Nowak
2016, Results, Eqs. (5)–(7); Methods, Eqs. (37)–(46)). Let the cells of a tumour grown from one
cell divide at rate `b` and die at rate `d`, with `0 ≤ d < b`, let `δ = d / b`, and let `u` be real
(for `0 ≤ u ≤ 1`, the probability that a division gives a new passenger). Write
`μ_z = fractionLaw z δ`, the law, in the large-time model, of the eventual cell fraction of a
passenger with a surviving lineage that arose beside `z ≥ 1` other cells
(`PassengerMutationFraction.eventual_passenger_fraction`), and `p = 1 / (1 + δ)`. For a set `S`
of cell fractions, `IsFirstStepSolution u δ S m` states the source's equations for the expected
number of passengers whose eventual fraction lies in `S`, conditioned on non-extinction:
`m 1 = u (1 - δ) μ_1(S) + m 2`, `m k = u (1 - δ) / (1 + δ) μ_k(S) + p m (k + 1) + (1 - p) m (k - 1)`
for `k ≥ 2`, and `m k → 0` as `k → ∞`; the source's expected number is `m 1`. For `k ≥ 2` the
equations use the probabilities `p` and `1 - p` that the process without conditioning next divides
or loses a cell, so, when `δ > 0`, they are not the first-step equations of the conditioned
process. The series below run over the numbers `z = 1, 2, …` of other cells.

* For every set `S` such that `∑_{z ≥ 1} μ_z(S)` converges, the equations have a solution, and
  every solution has `m 1 = ∑_{z ≥ 1} u μ_z(S)`.
* **Subclonal passengers.** For `0 < α < 1` and `q = 1 - α (1 - δ)`: `μ_z((α, 1)) = q^z - δ^z`
  for every natural `z`, the equations for `S = (α, 1)` have a solution, and every solution has
  `m 1 = ∑_{z ≥ 1} u (q^z - δ^z) = u (1 - α) / ((1 - δ) α)`.
* **Clonal passengers.** `μ_z({1}) = δ^z` for every natural `z`, the equations for `S = {1}` have
  a solution, and every solution has `m 1 = ∑_{z ≥ 1} u δ^z = δ u / (1 - δ)`.
* **Allele-frequency form.** For `0 < f < 1/4`, taking the allele frequency of a mutation to be
  half its cell fraction, the equations for the cell fractions `x` with `x / 2 ∈ (f, 1/4)` have a
  solution, and every solution has `m 1 = u / (2 (1 - δ)) (1/f - 1/0.25)`.
* For all real `u'` and `δ'`, `u / (2 (1 - δ)) (1/f - 1/0.25) = u' / (2 (1 - δ')) (1/f - 1/0.25)`
  for every `0 < f < 1/4` if and only if `u / (1 - δ) = u' / (1 - δ')`: this `1/f` law determines
  `u / (1 - δ)`, and pairs `(u, δ)` with the same `u / (1 - δ)` give the same law. -/
theorem expected_clonal_subclonal_passengers {b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) (u : ℝ) :
    let δ := d / b
    (∀ S : Set ℝ, (Summable fun z : ℕ ↦ (fractionLaw (z + 1) δ).real S) →
      (∃ m, IsFirstStepSolution u δ S m) ∧
      ∀ m, IsFirstStepSolution u δ S m →
        HasSum (fun z : ℕ ↦ u * (fractionLaw (z + 1) δ).real S) (m 1)) ∧
    (∀ α ∈ Ioo (0 : ℝ) 1,
      (∀ z : ℕ, (fractionLaw z δ).real (Ioo α 1) = (1 - α * (1 - δ)) ^ z - δ ^ z) ∧
      (∃ m, IsFirstStepSolution u δ (Ioo α 1) m) ∧
      ∀ m, IsFirstStepSolution u δ (Ioo α 1) m →
        HasSum (fun z : ℕ ↦ u * ((1 - α * (1 - δ)) ^ (z + 1) - δ ^ (z + 1))) (m 1) ∧
        m 1 = u * (1 - α) / ((1 - δ) * α)) ∧
    ((∀ z : ℕ, (fractionLaw z δ).real {1} = δ ^ z) ∧
      (∃ m, IsFirstStepSolution u δ {1} m) ∧
      ∀ m, IsFirstStepSolution u δ {1} m →
        HasSum (fun z : ℕ ↦ u * δ ^ (z + 1)) (m 1) ∧ m 1 = δ * u / (1 - δ)) ∧
    (∀ f ∈ Ioo (0 : ℝ) (1 / 4),
      (∃ m, IsFirstStepSolution u δ {x | x / 2 ∈ Ioo f (1 / 4)} m) ∧
      ∀ m, IsFirstStepSolution u δ {x | x / 2 ∈ Ioo f (1 / 4)} m →
        m 1 = u / (2 * (1 - δ)) * (1 / f - 1 / 0.25)) ∧
    ∀ u' δ' : ℝ, (∀ f ∈ Ioo (0 : ℝ) (1 / 4),
      u / (2 * (1 - δ)) * (1 / f - 1 / 0.25) = u' / (2 * (1 - δ')) * (1 / f - 1 / 0.25)) ↔
      u / (1 - δ) = u' / (1 - δ') := by
  intro δ
  have hδ : δ ∈ Ico 0 1 := death_div_birth_mem_Ico hd hdb
  have hδc : δ ∈ Icc 0 1 := ⟨hδ.1, hδ.2.le⟩
  have hgen (S : Set ℝ) (hS : Summable fun z : ℕ ↦ (fractionLaw (z + 1) δ).real S) :
      (∃ m, IsFirstStepSolution u δ S m) ∧ ∀ m, IsFirstStepSolution u δ S m →
        HasSum (fun z : ℕ ↦ u * (fractionLaw (z + 1) δ).real S) (m 1) :=
    ⟨exists_isFirstStepSolution u hδ hS, fun _ h ↦ h.hasSum hδ hS⟩
  refine ⟨hgen, fun α hα ↦ ?_, ?_, fun f hf ↦ ?_, fun u' δ' ↦ alleleFrequencyLaw_eq_iff u δ u' δ'⟩
  · -- Subclonal passengers.
    have hS (z : ℕ) := fractionLaw_real_Ioo_one z hδc ⟨hα.1.le, hα.2⟩
    have hsum : Summable fun z : ℕ ↦ (fractionLaw (z + 1) δ).real (Ioo α 1) := by
      simp only [hS]
      exact (summable_base_pow hδ ⟨hα.1, hα.2.le⟩).sub (hasSum_pow_succ hδ.1 hδ.2).summable
    refine ⟨hS, (hgen _ hsum).1, fun m hm ↦ ?_⟩
    have h := (hgen _ hsum).2 m hm
    simp only [hS] at h
    exact ⟨h, h.unique (hasSum_subclonal u hδ hα)⟩
  · -- Clonal passengers.
    have hS (z : ℕ) := fractionLaw_atom z hδ.1
    have hsum : Summable fun z : ℕ ↦ (fractionLaw (z + 1) δ).real {1} := by
      simp only [hS]
      exact (hasSum_pow_succ hδ.1 hδ.2).summable
    refine ⟨hS, (hgen _ hsum).1, fun m hm ↦ ?_⟩
    have h := (hgen _ hsum).2 m hm
    simp only [hS] at h
    exact ⟨h, h.unique (hasSum_clonal u hδ)⟩
  · -- Allele frequencies in `(f, 1/4)`: cell fractions in `(2f, 1/2)`.
    have hset : {x : ℝ | x / 2 ∈ Ioo f (1 / 4)} = Ioo (2 * f) (2 * (1 / 4)) := by
      ext x
      simp only [mem_ofPred_eq, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hS (z : ℕ) : (fractionLaw z δ).real {x : ℝ | x / 2 ∈ Ioo f (1 / 4)} =
        (1 - 2 * f * (1 - δ)) ^ z - (1 - 2 * (1 / 4) * (1 - δ)) ^ z := by
      rw [hset]
      exact fractionLaw_real_Ioo z hδc (by linarith [hf.1]) (by linarith [hf.2]) (by norm_num)
    have hsum : Summable fun z : ℕ ↦ (fractionLaw (z + 1) δ).real {x | x / 2 ∈ Ioo f (1 / 4)} := by
      simp only [hS]
      exact (summable_base_pow (a := 2 * f) hδ ⟨by linarith [hf.1], by linarith [hf.2]⟩).sub
        (summable_base_pow (a := 2 * (1 / 4)) hδ ⟨by norm_num, by norm_num⟩)
    refine ⟨(hgen _ hsum).1, fun m hm ↦ ?_⟩
    have h := (hgen _ hsum).2 m hm
    simp only [hS] at h
    have h' := hasSum_alleleFrequency u hδ hf.1 hf.2 (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    rw [h.unique (by simpa [mul_assoc] using h')]
    norm_num

end Domains.Biology.CancerGenomics.ClonalSubclonalPassengers
