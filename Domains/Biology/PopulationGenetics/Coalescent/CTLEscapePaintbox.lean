/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Paintbox
public import MathlibExt.Probability.Process.IteratedRandomMap
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential

/-!
# Paintbox coalescence of HIV lineages under symmetric CTL attack

Leviyang (2012) models HIV-infected cells in one host while cytotoxic T lymphocytes (CTLs) attack
`e` viral epitopes, and describes the genealogy of cells sampled after the virus has escaped every
epitope by explicit paintbox partitions. This file holds the model of the linear escape graph, the
paintboxes and their elementary properties. The limit theorem (the source's Theorem 3.1) is stated
in `WantedExt.Biology.PopulationGenetics.Coalescent.CTLEscapePaintboxWanted`; the source's
analogous statement for the full escape graph (Definitions 2 and 3, Theorem 3.2) is not stated.

## Variants and death rates

A variant is a binary word of length `e` with a `1` (here `true`) at each epitope that an escape
mutation has removed, and the variant class `𝓔_i` is the set of words with `i` ones. The linear
escape graph keeps the words `1⋯10⋯0`: `linearVariant e i` is its word with `i` ones, distinct
classes give distinct words (`linearVariant_inj`), and one escape mutation at epitope `i` turns
`linearVariant e i` into `linearVariant e (i + 1)` (`update_linearVariant`). The model below
therefore labels a cell of the linear escape graph by its class `i`. Under symmetric attack a cell
of class `𝓔_i` dies at rate `k_i = 1 + (e - i) Δk` (`deathRate`), time being measured in
infected-cell lifetimes and `Δk` being the killing rate at one epitope; one more escape lowers the
rate by `Δk` (`deathRate_sub_deathRate_succ`).

## The stochastic model

With target-cell density `h`, population scale `E`, infection rate `γ`, target-cell turnover rate
`g` and mutation probability `μ` per infection, the source's system (2.12) is

`dh/dt = g (1 - h - ∑_{v'} e_{v'} h)`,
`de_v = (1/E) (dP(γ E e_v h) - dP(k_v E e_v) + ∑_{v' ∈ 𝓟(v)} dP(μ γ E e_{v'} h))`,

where the `dP(·)` are independent Poisson increments with the indicated rates, `e_v` is the number
of cells of variant `v` divided by `E` and `𝓟(v)` is the set of parents of `v`. On the linear
escape graph a cell of class `𝓔_i` thus infects a target cell, making a cell of its own class, at
rate `γ h`, makes a cell of class `𝓔_{i+1}` by an escape mutation at rate `μ γ h` when `i < e`,
and dies at rate `k_i` (`cellRates`). Between these events the number of infected cells is fixed
and `h` solves its differential equation explicitly (`targetFlow`, `hasDerivAt_targetFlow`).

The process starts from the source's initial state (2.13): `h(0) = 1 / γ` and `⌊E (γ - 1)⌋`
cells of class `𝓔_0`, from the attack-free (pre-attack) equilibrium with densities `1 / γ` and
`γ - 1` (`initialState_equilibrium`), `⌊μ E⌋` cells of class `𝓔_1` when `1 ≤ e`, and no cells of
higher classes (`initialState`). The source writes the `𝓔_1` value as `e_v(0) = μ E`. In its scaled
variables that is `μ E²` cells, more than the `E (γ - 1)` cells of `𝓔_0` once `μ E → ∞`, while the
sentence before it counts `O(μ E)` cells of each `𝓔_1` variant; we read it as `μ E` cells (a
derived correction).

A `State` records `h` and the list of infected cells, each with its class and the index of its
ancestor at time `0`, so that common ancestry at time `0` is equality of these indices. The jump
chain of the process is driven by independent inputs `(ξ, U)` with `ξ` exponential of mean `1` and
`U` uniform on `[0, 1]` (`inputLaw`). From a nonempty state the next event happens when the total
event rate integrated along `targetFlow` (`cumulativeRate`) reaches `ξ` (`holdingTime`), and `U`
chooses the event with probability proportional to its rate at that time (`pickIndex`,
`applyEvent`, `step`); `ProbabilityTheory.IteratedRandomMap.run` iterates `step`.

Sampling `n` cells uniformly without replacement, `sampleAncestryProb` is the probability that
their partition by common ancestry at time `0` is a given partition `Δ` of `Fin n`. The source
samples after the virus has escaped CTL attack, when every cell has class `𝓔_e`; here the sample is
taken at the first such state (`IsEscaped`), and `genealogyProb P E μ n Δ` is the probability
`P(Π(0) = Δ)` that the sample has ancestral partition `Δ`, counting `0` on the paths that never
escape.

## The paintboxes (Definition 1)

The weight `Γ^{(i)} = e^{2 W₁} W₂ B(2 Δk / k_i)` has `W₁, W₂` exponential of mean `1` and an
independent Bernoulli factor (`sweepWeightLaw`). The source does not define `k_i`; we take the
death rate `deathRate e Δk i` of the class `𝓔_i`, which dominates while the escape mutants of class
`𝓔_{i+2}` arise (derived). Then the success probability `survivalProb e Δk i = 2 Δk / k_i` is
`1 - k_{i+2} / k_i` (`survivalProb_eq`), and it lies in `[0, 1]` for `i + 2 ≤ e`
(`survivalProb_mem_Icc`). For `Δk > 0` this is the survival probability `1 - d / b` of a linear
birth–death process with birth rate `b = k_i` and death rate `d = k_{i+2}`
(`MathlibExt.Probability.InhomogeneousLinearBirthDeath.survivalProb_const`); that a new escape
mutant follows such a process while `𝓔_i` dominates is the source's argument (§3.1 and §5.1), not
proved here.

The paintbox `Ξ_{A,i}` (`sweepPaintbox`) paints with `K` colours, `K` Poisson of mean `A`, whose
weights are independent copies of `Γ^{(i)}`, and merges the blocks of each colour
(`ProbabilityTheory.Paintbox.poissonPaintMatrix`). When the weights sum to `0` the source's
painting probabilities `Γ_j / ∑_{j'} Γ_{j'}` are undefined; there nothing merges, by convention.
The product `(∏_{i=0}^{e-2} Ξ_{A,i})(Π(T_sample))` applies `Ξ_{A,e-2}` first, to the partition
into singletons, and `Ξ_{A,0}` last (`escapePaintbox`, `escapePaintboxLaw`). It is a probability
distribution on the partitions of the sample (`escapePaintbox_mem_rowStochastic`,
`escapePaintboxLaw_nonneg`, `sum_escapePaintboxLaw`), and for `e ≤ 1` it is the point mass at the
partition into singletons (`escapePaintboxLaw_of_le_one`).

## References

* S. Leviyang, "The coalescence of intrahost HIV lineages under symmetric CTL attack", Bull. Math.
  Biol. 74 (2012), 1818–1856, doi:10.1007/s11538-012-9737-x. Numbering of the preprint
  arXiv:1108.0686v1: Section 2 (escape graphs, the system (2.12), symmetric attack (2.11) and the
  initial state (2.13)) and Section 3 (Eq. (3.14), Definition 1 and Theorem 3.1).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory ProbabilityTheory.Paintbox
open scoped NNReal ENNReal

namespace Domains.Biology.PopulationGenetics.Coalescent.CTLEscapePaintbox

/-! ### The linear escape graph and the death rates -/

/-- **The variant of the linear escape graph with `i` escape mutations** (Leviyang 2012, §2.1):
the binary word of length `e` whose letter at epitope `j` is `true` (the source's `1`, the epitope
removed by an escape mutation) exactly when `j < i`. For `i ≤ e` it is the word `1⋯10⋯0` with `i`
ones (`card_linearVariant`); for `i ≥ e` every letter is `true`.
Source: Leviyang (2012), arXiv:1108.0686v1, §2.1 and Eq. (2.2). -/
def linearVariant (e i : ℕ) : Fin e → Bool := fun j => decide ((j : ℕ) < i)

/-- For `i ≤ e` (`hi`), the word `linearVariant e i` has exactly `i` letters `true`: it lies in
the variant class `𝓔_i` of the words with `i` escape mutations.
Source: Leviyang (2012), arXiv:1108.0686v1, §2.1 and §2.3 (Eq. (2.10)). -/
theorem card_linearVariant {e i : ℕ} (hi : i ≤ e) :
    #(univ.filter fun j : Fin e => linearVariant e i j = true) = i := by
  have h : (univ.filter fun j : Fin e => linearVariant e i j = true) =
      (univ : Finset (Fin i)).map (Fin.castLEEmb hi) := by
    ext j
    simp only [linearVariant, decide_eq_true_eq, mem_filter, mem_univ, true_and, mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨j, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
  rw [h, card_map, card_univ, Fintype.card_fin]

/-- For `i ≤ e` (`hi`) and `i' ≤ e` (`hi'`), `linearVariant e i = linearVariant e i'` if and
only if `i = i'`. Together with `card_linearVariant`, which puts `linearVariant e i` in the class
`𝓔_i`, this shows that the linear escape graph has one variant in each class `𝓔_0, …, 𝓔_e`.
Source: Leviyang (2012), arXiv:1108.0686v1, §2.1 and §2.3. -/
theorem linearVariant_inj {e i i' : ℕ} (hi : i ≤ e) (hi' : i' ≤ e) :
    linearVariant e i = linearVariant e i' ↔ i = i' :=
  ⟨fun h => by rw [← card_linearVariant hi, ← card_linearVariant hi', h], fun h => h ▸ rfl⟩

/-- **The edges of the linear escape graph.** For `i < e` (`hi`), changing the letter of
`linearVariant e i` at epitope `i` to `true`, one escape mutation, gives `linearVariant e (i + 1)`:
the variant with `i` escapes is the parent of the variant with `i + 1` escapes.
Source: Leviyang (2012), arXiv:1108.0686v1, §2.1. -/
theorem update_linearVariant {e i : ℕ} (hi : i < e) :
    Function.update (linearVariant e i) ⟨i, hi⟩ true = linearVariant e (i + 1) := by
  funext j
  by_cases hj : j = ⟨i, hi⟩
  · subst hj
    simp [linearVariant]
  · rw [Function.update_of_ne hj]
    have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    simp only [linearVariant, decide_eq_decide]
    omega

/-- **The death rate of a cell of class `𝓔_i` under symmetric CTL attack** (Leviyang 2012,
Eq. (2.11)): `k_i = 1 + (e - i) Δk`, for `e` attacked epitopes and the CTL killing rate `Δk` at
one epitope. Time is measured in infected-cell lifetimes, so that `1` is the death rate without CTL
attack, and a cell with `i` escape mutations is attacked at the remaining `e - i` epitopes (the
subtraction is in `ℕ`, so the rate is `1` for `i ≥ e`).
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (2.11). -/
noncomputable def deathRate (e : ℕ) (Δk : ℝ) (i : ℕ) : ℝ := 1 + ((e - i : ℕ) : ℝ) * Δk

/-- For `i < e` (`hi`) and every `Δk`, one more escape mutation lowers the death rate by the
killing rate at one epitope: `deathRate e Δk i - deathRate e Δk (i + 1) = Δk`.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (2.11). -/
theorem deathRate_sub_deathRate_succ {e i : ℕ} (Δk : ℝ) (hi : i < e) :
    deathRate e Δk i - deathRate e Δk (i + 1) = Δk := by
  unfold deathRate
  rw [show e - i = e - (i + 1) + 1 by omega]
  push_cast
  ring

/-- For a nonnegative killing rate `Δk` (`hΔk`), every death rate is at least the rate `1` without
CTL attack: `1 ≤ deathRate e Δk i` for all `e` and `i`.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (2.11). -/
theorem one_le_deathRate (e : ℕ) {Δk : ℝ} (hΔk : 0 ≤ Δk) (i : ℕ) : 1 ≤ deathRate e Δk i := by
  unfold deathRate
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (e - i)) hΔk
  linarith

/-- **The Bernoulli parameter of the sweep weight** `2 Δk / k_i` (Leviyang 2012, Eq. (3.14)),
with `k_i = deathRate e Δk i` the death rate of the class `𝓔_i` (the source writes `k_i` without
defining it; this reading is derived).
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (3.14). -/
noncomputable def survivalProb (e : ℕ) (Δk : ℝ) (i : ℕ) : ℝ := 2 * Δk / deathRate e Δk i

private theorem deathRate_eq_add {e i : ℕ} (Δk : ℝ) (hi : i + 2 ≤ e) :
    deathRate e Δk i = deathRate e Δk (i + 2) + 2 * Δk := by
  unfold deathRate
  rw [show e - i = e - (i + 2) + 2 by omega]
  push_cast
  ring

/-- **The Bernoulli parameter as `1 - k_{i+2} / k_i`.** For `Δk ≥ 0` (`hΔk`) and `i + 2 ≤ e`
(`hi`), `survivalProb e Δk i = 1 - deathRate e Δk (i + 2) / deathRate e Δk i`, that is
`2 Δk / k_i = 1 - k_{i+2} / k_i` with `k_i = deathRate e Δk i`. (Context, not proved here: for
`Δk > 0` this is the survival probability `1 - d / b` of a linear birth–death process with
`b = k_i` and `d = k_{i+2}`, compare
`MathlibExt.Probability.InhomogeneousLinearBirthDeath.survivalProb_const`; the source's §3.1 and
§5.1 explain why these rates apply to a new escape mutant of class `𝓔_{i+2}` while `𝓔_i`
dominates.)
Source: Leviyang (2012), arXiv:1108.0686v1, Eqs. (2.11) and (3.14), §3.1 and §5.1. -/
theorem survivalProb_eq {e i : ℕ} {Δk : ℝ} (hΔk : 0 ≤ Δk) (hi : i + 2 ≤ e) :
    survivalProb e Δk i = 1 - deathRate e Δk (i + 2) / deathRate e Δk i := by
  have h0 : deathRate e Δk i ≠ 0 := (lt_of_lt_of_le one_pos (one_le_deathRate e hΔk i)).ne'
  unfold survivalProb
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h0, deathRate_eq_add Δk hi]
  ring

/-- For `Δk ≥ 0` (`hΔk`) and `i + 2 ≤ e` (`hi`), `survivalProb e Δk i ∈ [0, 1]`: the Bernoulli
parameter of `Γ^{(i)}` is a probability for every `i = 0, …, e - 2`.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (3.14). -/
theorem survivalProb_mem_Icc {e i : ℕ} {Δk : ℝ} (hΔk : 0 ≤ Δk) (hi : i + 2 ≤ e) :
    survivalProb e Δk i ∈ Set.Icc 0 1 := by
  have h1 := one_le_deathRate e hΔk i
  have h2 := one_le_deathRate e hΔk (i + 2)
  have h3 := deathRate_eq_add Δk hi
  rw [survivalProb_eq hΔk hi]
  constructor
  · rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  · have : 0 ≤ deathRate e Δk (i + 2) / deathRate e Δk i := div_nonneg (by linarith) (by linarith)
    linarith

/-! ### The paintboxes -/

/-- **The law of the sweep weight `Γ^{(i)}`** (Leviyang 2012, Eq. (3.14)):
`Γ^{(i)} = e^{2 W₁} W₂ B` for independent `W₁, W₂` exponential with mean `1` and `B` Bernoulli with
success probability `p = survivalProb e Δk i`. It is written as the mixture of the point mass at
`0` (the case `B = 0`), with weight `1 - p`, and of the law of `e^{2 W₁} W₂` (the case `B = 1`),
with weight `p`; the weights are `ENNReal.ofReal (1 - p)` and `ENNReal.ofReal p`.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (3.14). -/
noncomputable def sweepWeightLaw (e : ℕ) (Δk : ℝ) (i : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - survivalProb e Δk i) • Measure.dirac 0 +
    ENNReal.ofReal (survivalProb e Δk i) •
      ((expMeasure 1).prod (expMeasure 1)).map fun w : ℝ × ℝ => Real.exp (2 * w.1) * w.2

/-- For `Δk ≥ 0` (`hΔk`) and `i + 2 ≤ e` (`hi`), `sweepWeightLaw e Δk i` is a probability
measure.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (3.14). -/
theorem isProbabilityMeasure_sweepWeightLaw {e i : ℕ} {Δk : ℝ} (hΔk : 0 ≤ Δk)
    (hi : i + 2 ≤ e) : IsProbabilityMeasure (sweepWeightLaw e Δk i) := by
  obtain ⟨h0, h1⟩ := survivalProb_mem_Icc hΔk hi
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have hm : Measurable fun w : ℝ × ℝ => Real.exp (2 * w.1) * w.2 := by fun_prop
  have : IsProbabilityMeasure (((expMeasure 1).prod (expMeasure 1)).map
      fun w : ℝ × ℝ => Real.exp (2 * w.1) * w.2) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  constructor
  simp only [sweepWeightLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]
  simp

private theorem ae_nonneg_expMeasure : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
  rw [ae_iff]
  have : {x : ℝ | ¬0 ≤ x} = Set.Iio 0 := by
    ext
    simp
  rw [this, expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

/-- For all `e`, `Δk` and `i`, the sweep weight is nonnegative almost surely: `0 ≤ x` for almost
every `x` with respect to `sweepWeightLaw e Δk i`.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (3.14). -/
theorem ae_nonneg_sweepWeightLaw (e : ℕ) (Δk : ℝ) (i : ℕ) :
    ∀ᵐ x ∂sweepWeightLaw e Δk i, 0 ≤ x := by
  have hm : Measurable fun w : ℝ × ℝ => Real.exp (2 * w.1) * w.2 := by fun_prop
  have h2 : ∀ᵐ w ∂(expMeasure 1).prod (expMeasure 1), 0 ≤ Real.exp (2 * w.1) * w.2 :=
    (Measure.quasiMeasurePreserving_snd.ae ae_nonneg_expMeasure).mono fun w hw =>
      mul_nonneg (Real.exp_pos _).le hw
  rw [sweepWeightLaw, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Ici).2 le_rfl) _,
    Measure.ae_smul_measure ((ae_map_iff hm.aemeasurable measurableSet_Ici).2 h2) _⟩

/-- **The paintbox `Ξ_{A,i}`** (Leviyang 2012, Definition 1) acting on the partitions of a sample
of `n` lineages: draw `K` with the Poisson law of mean `A`, weights `Γ_1, …, Γ_K` independent with
the law `sweepWeightLaw e Δk i` of `Γ^{(i)}`, paint each block independently with colour `j` with
probability `Γ_j / ∑_{j'} Γ_{j'}`, and merge the blocks of each colour
(`ProbabilityTheory.Paintbox.poissonPaintMatrix`; nothing merges when the weights sum to `0`,
where the source's painting probabilities are undefined).
Source: Leviyang (2012), arXiv:1108.0686v1, Definition 1 and Eqs. (3.14)–(3.15). -/
noncomputable def sweepPaintbox (A : ℝ≥0) (e : ℕ) (Δk : ℝ) (i n : ℕ) :
    Matrix (Finpartition (univ : Finset (Fin n))) (Finpartition (univ : Finset (Fin n))) ℝ :=
  poissonPaintMatrix A (sweepWeightLaw e Δk i)

/-- For every `A ≥ 0` and `n`, `Δk ≥ 0` (`hΔk`) and `i + 2 ≤ e` (`hi`), the paintbox `Ξ_{A,i}` is a
Markov transition matrix on the partitions of the sample: `sweepPaintbox A e Δk i n` is
row-stochastic.
Source: Leviyang (2012), arXiv:1108.0686v1, Definition 1. -/
theorem sweepPaintbox_mem_rowStochastic (A : ℝ≥0) {e i : ℕ} {Δk : ℝ} (hΔk : 0 ≤ Δk)
    (hi : i + 2 ≤ e) (n : ℕ) :
    sweepPaintbox A e Δk i n ∈ Matrix.rowStochastic ℝ (Finpartition (univ : Finset (Fin n))) := by
  have := isProbabilityMeasure_sweepWeightLaw hΔk hi
  exact poissonPaintMatrix_mem_rowStochastic A (ae_nonneg_sweepWeightLaw e Δk i)

/-- **The product of the sweep paintboxes** `∏_{i=0}^{e-2} Ξ_{A,i}` (Leviyang 2012,
Theorem 3.1): independent paintboxes applied in turn, `Ξ_{A,e-2}` first and `Ξ_{A,0}` last, as in
the source's `(∏_{i=0}^{1} Ξ_{A,i})(Π) = Ξ_{A,0}(Ξ_{A,1}(Π))` for `e = 3` (Eq. (3.18)). As
transition matrices this is the product `Ξ_{A,e-2} ⋯ Ξ_{A,0}`, and the identity matrix for
`e ≤ 1`.
Source: Leviyang (2012), arXiv:1108.0686v1, Theorem 3.1 and Eq. (3.18). -/
noncomputable def escapePaintbox (A : ℝ≥0) (e : ℕ) (Δk : ℝ) (n : ℕ) :
    Matrix (Finpartition (univ : Finset (Fin n))) (Finpartition (univ : Finset (Fin n))) ℝ :=
  ((List.range (e - 1)).reverse.map fun i => sweepPaintbox A e Δk i n).prod

/-- **The paintbox law of the ancestral partition** (Leviyang 2012, Theorem 3.1): the probability
`P((∏_{i=0}^{e-2} Ξ_{A,i})(Π(T_sample)) = Δ)` that the product of the sweep paintboxes, applied to
the partition `⊥` of the `n` sampled lineages into singletons, gives the partition `Δ`.
Source: Leviyang (2012), arXiv:1108.0686v1, Theorem 3.1. -/
noncomputable def escapePaintboxLaw (A : ℝ≥0) (e : ℕ) (Δk : ℝ) (n : ℕ)
    (Δ : Finpartition (univ : Finset (Fin n))) : ℝ :=
  escapePaintbox A e Δk n ⊥ Δ

/-- For every `A ≥ 0`, `e` and `n` and for `Δk ≥ 0` (`hΔk`), the product of the sweep paintboxes
is row-stochastic.
Source: Leviyang (2012), arXiv:1108.0686v1, Theorem 3.1. -/
theorem escapePaintbox_mem_rowStochastic (A : ℝ≥0) (e : ℕ) {Δk : ℝ} (hΔk : 0 ≤ Δk) (n : ℕ) :
    escapePaintbox A e Δk n ∈ Matrix.rowStochastic ℝ (Finpartition (univ : Finset (Fin n))) := by
  refine Submonoid.list_prod_mem _ fun M hM => ?_
  simp only [List.mem_map, List.mem_reverse, List.mem_range] at hM
  obtain ⟨i, hi, rfl⟩ := hM
  exact sweepPaintbox_mem_rowStochastic A hΔk (by omega) n

/-- For every `A ≥ 0`, `e`, `n` and partition `Δ`, and for `Δk ≥ 0` (`hΔk`), the paintbox
probability `escapePaintboxLaw A e Δk n Δ` is nonnegative.
Source: Leviyang (2012), arXiv:1108.0686v1, Theorem 3.1. -/
theorem escapePaintboxLaw_nonneg (A : ℝ≥0) (e : ℕ) {Δk : ℝ} (hΔk : 0 ≤ Δk) (n : ℕ)
    (Δ : Finpartition (univ : Finset (Fin n))) : 0 ≤ escapePaintboxLaw A e Δk n Δ :=
  Matrix.nonneg_of_mem_rowStochastic (escapePaintbox_mem_rowStochastic A e hΔk n)

/-- For every `A ≥ 0`, `e` and `n`, and for `Δk ≥ 0` (`hΔk`), the paintbox probabilities of the
partitions of the sample sum to `1`.
Source: Leviyang (2012), arXiv:1108.0686v1, Theorem 3.1. -/
theorem sum_escapePaintboxLaw (A : ℝ≥0) (e : ℕ) {Δk : ℝ} (hΔk : 0 ≤ Δk) (n : ℕ) :
    ∑ Δ, escapePaintboxLaw A e Δk n Δ = 1 :=
  Matrix.sum_row_of_mem_rowStochastic (escapePaintbox_mem_rowStochastic A e hΔk n) ⊥

/-- With at most one attacked epitope (`he : e ≤ 1`) the product of the sweep paintboxes is empty:
for every `A`, `Δk`, `n` and partition `Δ`, `escapePaintboxLaw A e Δk n Δ` is `1` if `Δ` is the
partition into singletons and `0` otherwise.
Source: Leviyang (2012), arXiv:1108.0686v1, Theorem 3.1. -/
theorem escapePaintboxLaw_of_le_one (A : ℝ≥0) {e : ℕ} (he : e ≤ 1) (Δk : ℝ) (n : ℕ)
    (Δ : Finpartition (univ : Finset (Fin n))) :
    escapePaintboxLaw A e Δk n Δ = if Δ = ⊥ then 1 else 0 := by
  have : e - 1 = 0 := by omega
  simp only [escapePaintboxLaw, escapePaintbox, this, List.range_zero, List.reverse_nil,
    List.map_nil, List.prod_nil, Matrix.one_apply]
  simp only [eq_comm]

/-- With two attacked epitopes the product is the single paintbox `Ξ_{A,0}`: for every `A`, `Δk`
and `n`, `escapePaintbox A 2 Δk n = sweepPaintbox A 2 Δk 0 n`.
Source: Leviyang (2012), arXiv:1108.0686v1, Theorem 3.1. -/
theorem escapePaintbox_two (A : ℝ≥0) (Δk : ℝ) (n : ℕ) :
    escapePaintbox A 2 Δk n = sweepPaintbox A 2 Δk 0 n := by
  simp [escapePaintbox]

/-! ### The stochastic model -/

/-- **The parameters of the CTL-attack model** (Leviyang 2012, §2) that stay fixed in the small
population limit: the number `e` of attacked epitopes, the killing rate `Δk` at one epitope, the
infection rate `γ` and the turnover rate `g` of the uninfected target cells. The population scale
`E` and the mutation probability `μ` are separate arguments.
Source: Leviyang (2012), arXiv:1108.0686v1, §2.2–§2.3. -/
structure Params where
  /-- The number `e` of epitopes under CTL attack. -/
  e : ℕ
  /-- The CTL killing rate `Δk` at one epitope. -/
  Δk : ℝ
  /-- The infection rate `γ`. -/
  γ : ℝ
  /-- The turnover rate `g` of the uninfected target cells. -/
  g : ℝ

/-- **A state of the model on the linear escape graph**: the scaled density `h` of uninfected target
cells and the list of infected cells. A cell is a pair `(i, r)`: its variant class `i`, so that its
variant is `linearVariant e i`, and the index `r` of the cell present at time `0` from which it
descends.
Source: Leviyang (2012), arXiv:1108.0686v1, §2.2 and §2.4. -/
structure State where
  /-- The scaled density `h` of uninfected target cells. -/
  h : ℝ
  /-- The infected cells, each given by its variant class and the index of its ancestor at
  time `0`. -/
  cells : List (ℕ × ℕ)

/-- **The target-cell density between events**: a solution
`h(s) = 1 / (1 + c) + (h₀ - 1 / (1 + c)) e^{-g (1 + c) s}`, with `h(0) = h₀` (`targetFlow_zero`), of
`dh/ds = g (1 - h - c h)`, the target-cell equation of the system (2.12) while the total scaled
number `c = ∑_v e_v` of infected cells stays fixed (`hasDerivAt_targetFlow`); its uniqueness is not
proved here.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (2.12). -/
noncomputable def targetFlow (g c h₀ s : ℝ) : ℝ :=
  (1 + c)⁻¹ + (h₀ - (1 + c)⁻¹) * Real.exp (-(g * (1 + c) * s))

/-- For all `g`, `c` and `h₀`, the flow starts at `h₀`: `targetFlow g c h₀ 0 = h₀`.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (2.12). -/
theorem targetFlow_zero (g c h₀ : ℝ) : targetFlow g c h₀ 0 = h₀ := by
  simp [targetFlow]

/-- For all `g`, `h₀` and `s` and for `1 + c ≠ 0` (`hc`), `targetFlow g c h₀` solves the
target-cell equation of the system (2.12) with `c` infected cells per unit of `E`: its derivative at
`s` is `g (1 - h(s) - c h(s))` with `h = targetFlow g c h₀`.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (2.12). -/
theorem hasDerivAt_targetFlow (g h₀ s : ℝ) {c : ℝ} (hc : 1 + c ≠ 0) :
    HasDerivAt (targetFlow g c h₀)
      (g * (1 - targetFlow g c h₀ s - c * targetFlow g c h₀ s)) s := by
  have h := ((((hasDerivAt_id' s).const_mul (-(g * (1 + c)))).exp).const_mul
    (h₀ - (1 + c)⁻¹)).const_add (1 + c)⁻¹
  convert h using 1
  · funext r
    simp [targetFlow, neg_mul]
  · simp only [targetFlow]
    field_simp
    ring

/-- **The event rates of one infected cell of class `i`** at target-cell density `h` (Leviyang 2012,
Eq. (2.12) and Table 1, with `b_v = 1`), in the order: infection of a target cell producing a cell
of class `i` (rate `γ h`), infection with an escape mutation producing a cell of class `i + 1`
(rate `μ γ h` if `i < e`, and `0` for the fully escaped class), and death (rate `k_i`). They are
the per-cell rates of the source's Poisson increments `dP(γ E e_v h)`, `dP(μ γ E e_{v'} h)` and
`dP(k_v E e_v)`.
Source: Leviyang (2012), arXiv:1108.0686v1, Table 1 and Eq. (2.12). -/
noncomputable def cellRates (P : Params) (μ : ℝ) (i : ℕ) (h : ℝ) : List ℝ :=
  [P.γ * h, if i < P.e then μ * P.γ * h else 0, deathRate P.e P.Δk i]

/-- The rates of all the events from a list of infected cells at target-cell density `h`: the
three `cellRates` of each cell, cell after cell, so that event `j` is event `j % 3` of cell
`j / 3`.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (2.12). -/
noncomputable def eventRates (P : Params) (μ : ℝ) (cells : List (ℕ × ℕ)) (h : ℝ) : List ℝ :=
  cells.flatMap fun c => cellRates P μ c.1 h

/-- The total event rate integrated over the time interval `[0, s]` after the state `x`, along the
target-cell density `targetFlow P.g (x.cells.length / E) x.h` that holds until the next event.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (2.12). -/
noncomputable def cumulativeRate (P : Params) (E : ℕ) (μ : ℝ) (x : State) (s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s,
    (eventRates P μ x.cells (targetFlow P.g (x.cells.length / E) x.h r)).sum

/-- The time from the state `x` to the next event driven by the exponential input `ξ`: the
infimum (`sInf`) of the times `s ≥ 0` with `ξ ≤ cumulativeRate P E μ x s`.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (2.12). -/
noncomputable def holdingTime (P : Params) (E : ℕ) (μ : ℝ) (x : State) (ξ : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ ξ ≤ cumulativeRate P E μ x s}

/-- Scanning a list of weights `w_0, w_1, …` in order, the first index `j` with
`y < w_0 + ⋯ + w_j`, and the length of the list if there is none: `pickIndex (a :: l) y` is `0`
when `y < a` and `pickIndex l (y - a) + 1` otherwise.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (2.12). -/
noncomputable def pickIndex : List ℝ → ℝ → ℕ
  | [], _ => 0
  | a :: l, y => if y < a then 0 else pickIndex l (y - a) + 1

/-- The list of cells after event `j`, which is event `j % 3` of the cell `c` at position `j / 3`:
for `0`, a new cell `c` (same class and ancestor) is appended; for `1`, a new cell of the next class
with the ancestor of `c` is appended; for `2`, the cell `c` is removed. The list is unchanged when
there is no cell at position `j / 3`.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (2.12) and §2.4. -/
def applyEvent (cells : List (ℕ × ℕ)) (j : ℕ) : List (ℕ × ℕ) :=
  match cells[j / 3]? with
  | none => cells
  | some c =>
    if j % 3 = 0 then cells ++ [c]
    else if j % 3 = 1 then cells ++ [(c.1 + 1, c.2)]
    else cells.eraseIdx (j / 3)

/-- **One step of the jump chain** of the model (Leviyang 2012, Eq. (2.12)) on the linear escape
graph, driven by the input `u = (ξ, U)`: from a state with no infected cell nothing happens;
otherwise the next event happens after `s = holdingTime P E μ x ξ`, at the target-cell density
`h' = targetFlow P.g (x.cells.length / E) x.h s`, and it is the event `pickIndex w (U ∑ w)` for
the event rates `w = eventRates P μ x.cells h'`.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (2.12). -/
noncomputable def step (P : Params) (E : ℕ) (μ : ℝ) (x : State) (u : ℝ × ℝ) : State :=
  if x.cells = [] then x else
    ⟨targetFlow P.g (x.cells.length / E) x.h (holdingTime P E μ x u.1),
      applyEvent x.cells (pickIndex
        (eventRates P μ x.cells (targetFlow P.g (x.cells.length / E) x.h (holdingTime P E μ x u.1)))
        (u.2 * (eventRates P μ x.cells
          (targetFlow P.g (x.cells.length / E) x.h (holdingTime P E μ x u.1))).sum))⟩

/-- The law of one input `(ξ, U)` of the jump chain: `ξ` exponential with mean `1` and `U` uniform
on `[0, 1]`, independent.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (2.12). -/
noncomputable def inputLaw : Measure (ℝ × ℝ) :=
  (expMeasure 1).prod (volume.restrict (Set.Icc 0 1))

/-- The input law is a probability measure. -/
instance : IsProbabilityMeasure inputLaw := by
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  unfold inputLaw
  infer_instance

/-- **The initial state** (Leviyang 2012, Eq. (2.13)): target-cell density `h(0) = 1 / γ`,
`⌊E (γ - 1)⌋` cells of class `𝓔_0` (scaled density `(1 - h(0)) / h(0) = γ - 1`), `⌊μ E⌋` cells of
class `𝓔_1` when `1 ≤ e`, and no cells of higher classes; the cells carry the distinct ancestor
indices `0, 1, 2, …`. The source writes `e_v(0) = μ E` for the class `𝓔_1`; read in its scaled
variables this would be `μ E²` cells, and the number `μ E` of cells used here is derived from the
source's preceding count `O(μ E)`.
Source: Leviyang (2012), arXiv:1108.0686v1, Eq. (2.13) and §2.3. -/
noncomputable def initialState (P : Params) (E : ℕ) (μ : ℝ) : State :=
  ⟨P.γ⁻¹, (List.range ⌊(E : ℝ) * (P.γ - 1)⌋₊).map (fun r => (0, r)) ++
    (List.range (if 1 ≤ P.e then ⌊μ * E⌋₊ else 0)).map
      (fun r => (1, ⌊(E : ℝ) * (P.γ - 1)⌋₊ + r))⟩

/-- **The initial density `1 / γ` and the density `γ - 1` are the attack-free equilibrium.** For
every `E` and `μ` and for `γ ≠ 0` (`hγ`), the initial target-cell density `h₀ = 1 / γ` and the
scaled density `γ - 1` of class `𝓔_0` before the floor (the initial state has `⌊E (γ - 1)⌋` such
cells, besides its `⌊μ E⌋` cells of class `𝓔_1` when `1 ≤ e`) satisfy
`g (1 - h₀ - (γ - 1) h₀) = 0` and `γ h₀ = 1`, so that a cell's infection rate equals its death rate
`1` without CTL attack, and `(1 - h₀) / h₀ = γ - 1`: the attack-free (pre-attack) equilibrium of
the source's (2.5).
Source: Leviyang (2012), arXiv:1108.0686v1, Eqs. (2.5) and (2.13). -/
theorem initialState_equilibrium (P : Params) (E : ℕ) (μ : ℝ) (hγ : P.γ ≠ 0) :
    P.g * (1 - (initialState P E μ).h - (P.γ - 1) * (initialState P E μ).h) = 0 ∧
      P.γ * (initialState P E μ).h = 1 ∧
      (1 - (initialState P E μ).h) / (initialState P E μ).h = P.γ - 1 := by
  simp only [initialState]
  refine ⟨?_, mul_inv_cancel₀ hγ, ?_⟩
  · field_simp
    ring
  · field_simp

/-- **Complete escape**: the state has infected cells, and all of them have class `𝓔_e`, the
variant `1⋯1` with every epitope removed.
Source: Leviyang (2012), arXiv:1108.0686v1, §2.1 and §2.4. -/
def IsEscaped (e : ℕ) (x : State) : Prop := x.cells ≠ [] ∧ ∀ c ∈ x.cells, c.1 = e

/-- **The ancestral partition of a sample**: for a list of cells and a partition `Δ` of `Fin n`,
the probability that `n` cells drawn uniformly without replacement (an injection
`f : Fin n ↪ Fin #cells`) have partition `Δ` by common ancestry at time `0`, two sampled cells
being in one block when they carry the same ancestor index. It is the number of such injections
divided by the number `#cells (#cells - 1) ⋯ (#cells - n + 1)` of all injections
(`Nat.descFactorial`); with fewer than `n` cells it is `0` (`sampleAncestryProb_of_lt`).
Source: Leviyang (2012), arXiv:1108.0686v1, §2.4. -/
noncomputable def sampleAncestryProb (cells : List (ℕ × ℕ)) (n : ℕ)
    (Δ : Finpartition (univ : Finset (Fin n))) : ℝ :=
  (#{f : Fin n ↪ Fin cells.length |
      Finpartition.ofSetoid (Setoid.ker fun i => (cells.get (f i)).2) = Δ} : ℝ) /
    (cells.length.descFactorial n : ℝ)

/-- For every list of cells, `n` and partition `Δ`, `sampleAncestryProb cells n Δ` is
nonnegative.
Source: Leviyang (2012), arXiv:1108.0686v1, §2.4. -/
theorem sampleAncestryProb_nonneg (cells : List (ℕ × ℕ)) (n : ℕ)
    (Δ : Finpartition (univ : Finset (Fin n))) : 0 ≤ sampleAncestryProb cells n Δ := by
  unfold sampleAncestryProb
  positivity

/-- With fewer than `n` cells (`h : cells.length < n`) no sample of `n` distinct cells exists, and
`sampleAncestryProb cells n Δ = 0` for every partition `Δ`.
Source: Leviyang (2012), arXiv:1108.0686v1, §2.4. -/
theorem sampleAncestryProb_of_lt {cells : List (ℕ × ℕ)} {n : ℕ} (h : cells.length < n)
    (Δ : Finpartition (univ : Finset (Fin n))) : sampleAncestryProb cells n Δ = 0 := by
  simp [sampleAncestryProb, Nat.descFactorial_eq_zero_iff_lt.2 h]

/-- With at least `n` cells (`hn : n ≤ cells.length`), the ancestral partition of the sample is a
random partition: the probabilities `sampleAncestryProb cells n Δ` over the partitions `Δ` of
`Fin n` sum to `1`.
Source: Leviyang (2012), arXiv:1108.0686v1, §2.4. -/
theorem sum_sampleAncestryProb {cells : List (ℕ × ℕ)} {n : ℕ} (hn : n ≤ cells.length) :
    ∑ Δ, sampleAncestryProb cells n Δ = 1 := by
  unfold sampleAncestryProb
  rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _),
    card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  exact div_self (Nat.cast_ne_zero.2 (Nat.descFactorial_pos.2 hn).ne')

/-- The probability that a sample of `n` cells taken at complete escape has ancestral partition
`Δ`, given the input path `ω` of the jump chain started from `initialState P E μ`: at the first
index `m` at which the chain `ProbabilityTheory.IteratedRandomMap.run (step P E μ)` is in a state
of complete escape, `sampleAncestryProb` of that state, and `0` if the chain never reaches such a
state.
Source: Leviyang (2012), arXiv:1108.0686v1, §2.4. -/
noncomputable def escapeSampleProb (P : Params) (E : ℕ) (μ : ℝ) (n : ℕ)
    (Δ : Finpartition (univ : Finset (Fin n))) (ω : ℕ → ℝ × ℝ) : ℝ :=
  open Classical in
  if h : ∃ m, IsEscaped P.e (IteratedRandomMap.run (step P E μ) (initialState P E μ) ω m) then
    sampleAncestryProb
      (IteratedRandomMap.run (step P E μ) (initialState P E μ) ω (Nat.find h)).cells n Δ
  else 0

/-- **The law of the ancestral partition `Π(0)`** (Leviyang 2012, §2.4 and Theorem 3.1): the
probability `P(Π(0) = Δ)` that `n` cells sampled at complete escape, in the model with parameters
`P`, population scale `E` and mutation probability `μ`, have partition `Δ` by common ancestry at
time `0`, the start of CTL attack: the expectation of `escapeSampleProb` over input paths of
independent inputs with law `inputLaw` (`ProbabilityTheory.IteratedRandomMap.pathMeasure`).
Source: Leviyang (2012), arXiv:1108.0686v1, §2.4 and Theorem 3.1. -/
noncomputable def genealogyProb (P : Params) (E : ℕ) (μ : ℝ) (n : ℕ)
    (Δ : Finpartition (univ : Finset (Fin n))) : ℝ :=
  (∫⁻ ω, ENNReal.ofReal (escapeSampleProb P E μ n Δ ω)
    ∂IteratedRandomMap.pathMeasure inputLaw).toReal

end Domains.Biology.PopulationGenetics.Coalescent.CTLEscapePaintbox
