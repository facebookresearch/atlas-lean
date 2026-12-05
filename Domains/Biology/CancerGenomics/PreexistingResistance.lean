/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BirthDeathTumourTree
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import all Domains.Biology.CancerGenomics.BirthDeathTumourTree
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Expected pre-existing resistant cells in a birth–death tumour

A tumour grows from one drug-sensitive founder cell at time `0` as the linear birth–death cell
forest of `Domains.Biology.CancerGenomics.BirthDeathTumourTree` with `N₀ = 1`: every cell lives
an exponentially distributed time of rate `b + d` and then divides with probability
`b / (b + d)` or dies with probability `d / (b + d)`, independently of everything else. Every
potential cell `c` also carries a mutation coin `ξ c`, uniform on `[0, 1]` and independent of
everything else. When a sensitive cell `(i, p)` divides and its coin is less than `u`, its daughter
`(i, true :: p)` is resistant and its daughter `(i, false :: p)` is sensitive; both daughters
of a resistant cell are resistant, and resistant cells have the same rates `b` and `d`. `S(t)`
and `R(t)` are the numbers of sensitive and resistant cells alive at time `t`, and `E` is the
expectation under `modelLaw`.

For `0 ≤ b`, `0 ≤ d`, `0 < b + d`, `0 ≤ u ≤ 1` and `0 ≤ t`:

* `E[S(t) + R(t)] = e^{(b - d) t}` (`BirthDeathTumourTree.integral_popSize` with `N₀ = 1`, for
  the cell forest alone);
* `E[S(t)] = e^{(b - d - u b) t}` (`integral_sensitiveCount`);
* `E[R(t)] = e^{(b - d) t} - e^{(b - d - u b) t}` (`integral_resistantCount`), which equals
  `∫_0^t u b E[S(s)] e^{(b - d) (t - s)} ds` (`integral_resistantCount_eq_integral`);
* `u b t e^{(b - d - u b) t} ≤ E[R(t)] ≤ u b t e^{(b - d) t}` (`le_integral_resistantCount`,
  `integral_resistantCount_le`).

For `0 < b`, `0 ≤ d` and `0 < t`, the ratio `E[R(t)] / (u b t e^{(b - d) t})` tends to `1` as
`u → 0⁺` (`tendsto_integral_resistantCount_div`). For all real `u`, `b`, `r` and `t`,
`∫_0^t u b e^{r s} e^{r (t - s)} ds = u b t e^{r t}` (`integral_mutationInflow`).

At the time `T = (ln M) / (b - d)`, for `0 ≤ d < b` and `1 < M`:

* the first-order value is `u b T e^{(b - d) T} = u b M ln M / (b - d) = u M ln M / (1 - d / b)`
  for every real `u`, the last two being
  `∫_0^T u b e^{(b - d) s} e^{(b - d) (T - s)} ds` (`integral_mutationInflow_at_detection`);
* `E[S(T) + R(T)] = M`, `E[R(T)] ≤ u M ln M / (1 - d / b)` for `0 ≤ u ≤ 1`, and
  `E[R(T)] / (u M ln M / (1 - d / b))` tends to `1` as `u → 0⁺`
  (`integral_resistantCount_at_detection`).

## Main definitions

* `Coins`, `coinLaw`: the mutation coins and their law.
* `Mutates`, `IsResistant`: resistance mutations at divisions and resistant potential cells.
* `modelLaw`: the law of the cell noise and the coins together.
* `sensitiveCount`, `resistantCount`: `S(t)` and `R(t)`.

## Implementation notes

The probability space is `Noise × Coins` with `modelLaw = noiseLaw 0 ⊗ coinLaw`; the Poisson
coordinate of the cell noise is not used. The counts use `Set.ncard`, which is `0` on infinite
sets. The expectations are computed cell by cell with the private lemmas of
`Domains.Biology.CancerGenomics.BirthDeathTumourTree` behind its `integral_popSize` (imported
with `import all`): the cell at depth `k` of the founder's line is alive at time `t` with
probability `q^k e^{-λ t} (λ t)^k / k!`, where `q = b / (b + d)` and `λ = b + d`, and it is
sensitive, independently, with probability `(1 - u)^j`, where `j` is the number of `true`
choices on its line.

## References

* L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069),
  main text (branching-process model of pre-existing KRAS mutations; `b ≈ 0.25`, `d ≈ 0.18`
  per day) and Supplementary Appendix §§1.1, 2 and 4.
* Y. Iwasa, M. A. Nowak, F. Michor, *Evolution of resistance during clonal expansion*,
Genetics 172 (2006), 2557–2566, <https://doi.org/10.1534/genetics.105.049791>,
  abstract.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval NNReal ENNReal

namespace Domains.Biology.CancerGenomics.PreexistingResistance

open BirthDeathTumourTree

/-- **Mutation coins.** One coordinate in `[0, 1]` for every potential cell of the forest
`BirthDeathTumourTree.Cell`.

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), Supplementary Appendix §§1.1 and 2 (birth–death
model with rates `b`, `d` and resistance mutations per cell division). -/
abbrev Coins := Cell → I

/-- **Law of the mutation coins**: the product measure `Measure.infinitePi` of the uniform law
`volume` on `[0, 1]` over all potential cells.

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), Supplementary Appendix §§1.1 and 2 (birth–death
model with rates `b`, `d` and resistance mutations per cell division). -/
noncomputable def coinLaw : Measure Coins :=
  Measure.infinitePi fun _ : Cell ↦ (volume : Measure I)

instance : IsProbabilityMeasure coinLaw := by
  unfold coinLaw
  infer_instance

/-- **Resistance mutation at a division.** The division of the potential cell `c` produces a
resistant daughter when the coin of `c` is less than `u`: `(ξ c : ℝ) < u`.

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), Supplementary Appendix §§1.1 and 2 (birth–death
model with rates `b`, `d` and resistance mutations per cell division); Y. Iwasa, M. A. Nowak, F.
Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566,
<https://doi.org/10.1534/genetics.105.049791>, abstract (sensitive cells mutate into resistant
ones). -/
def Mutates (u : ℝ) (ξ : Coins) (c : Cell) : Prop :=
  ((ξ c : I) : ℝ) < u

/-- **Resistant potential cells.** The founder `(i, [])` is sensitive. The daughter `(i, x :: p)`
is resistant when its mother `(i, p)` is resistant, or when `x = true` and
`Mutates u ξ (i, p)`: at a mutating division of a sensitive mother the daughter
`(i, true :: p)` is resistant and the daughter `(i, false :: p)` is sensitive.

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), Supplementary Appendix §§1.1 and 2 (birth–death
model with rates `b`, `d` and resistance mutations per cell division); Y. Iwasa, M. A. Nowak, F.
Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566,
<https://doi.org/10.1534/genetics.105.049791>, abstract (sensitive cells mutate into resistant
ones). -/
def IsResistant (u : ℝ) (ξ : Coins) (i : ℕ) : List Bool → Prop
  | [] => False
  | x :: p => IsResistant u ξ i p ∨ (x = true ∧ Mutates u ξ (i, p))

/-- **Law of the tumour with resistance mutations**: the product of the noise law `noiseLaw 0` of
the cell forest (whose Poisson coordinate is not used here) and the law `coinLaw` of the mutation
coins.

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), Supplementary Appendix §§1.1 and 2 (birth–death
model with rates `b`, `d` and resistance mutations per cell division). -/
noncomputable def modelLaw : Measure (Noise × Coins) :=
  (noiseLaw 0).prod coinLaw

instance : IsProbabilityMeasure modelLaw := by
  unfold modelLaw
  infer_instance

/-- **Number of sensitive cells** `S(t)`: the number of cells alive at time `t` in the tumour
started from one founder (`N₀ = 1`) that are not resistant (`0` if infinitely many).

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), Supplementary Appendix §§1.1 and 2 (birth–death
model with rates `b`, `d` and resistance mutations per cell division); Y. Iwasa, M. A. Nowak, F.
Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566,
<https://doi.org/10.1534/genetics.105.049791>, abstract (mean number of resistant cells at detection
size `M`). -/
noncomputable def sensitiveCount (b d u t : ℝ) (ω : Noise × Coins) : ℕ :=
  {c : Cell | IsAlive 1 b d ω.1 t c ∧ ¬ IsResistant u ω.2 c.1 c.2}.ncard

/-- **Number of resistant cells** `R(t)`: the number of cells alive at time `t` in the tumour
started from one founder (`N₀ = 1`) that are resistant (`0` if infinitely many).

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), Supplementary Appendix §§1.1 and 2 (birth–death
model with rates `b`, `d` and resistance mutations per cell division); Y. Iwasa, M. A. Nowak, F.
Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566,
<https://doi.org/10.1534/genetics.105.049791>, abstract (mean number of resistant cells at detection
size `M`). -/
noncomputable def resistantCount (b d u t : ℝ) (ω : Noise × Coins) : ℕ :=
  {c : Cell | IsAlive 1 b d ω.1 t c ∧ IsResistant u ω.2 c.1 c.2}.ncard

/-! ### Measurability -/

private theorem measurableSet_isResistant (u : ℝ) (i : ℕ) :
    ∀ p : List Bool, MeasurableSet {ξ : Coins | IsResistant u ξ i p}
  | [] => MeasurableSet.const False
  | x :: p => (measurableSet_isResistant u i p).union ((MeasurableSet.const (x = true)).inter
      (measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply (i, p)))
        measurable_const))

/-! ### Sensitivity of a potential cell -/

/-- The mothers along the line of `p` whose division chose the daughter `true`. -/
private def checks : List Bool → Finset (List Bool)
  | [] => ∅
  | x :: p => if x then insert p (checks p) else checks p

private theorem length_lt_of_mem_checks :
    ∀ {p q : List Bool}, q ∈ checks p → q.length < p.length
  | [], q, h => by simp [checks] at h
  | x :: p, q, h => by
      cases x
      · simp only [checks, Bool.false_eq_true, ↓reduceIte] at h
        have := length_lt_of_mem_checks h
        simp only [List.length_cons]
        omega
      · simp only [checks, ↓reduceIte] at h
        rcases Finset.mem_insert.1 h with rfl | h
        · simp
        · have := length_lt_of_mem_checks h
          simp only [List.length_cons]
          omega

private theorem card_checks_false (p : List Bool) :
    (checks (false :: p)).card = (checks p).card := by
  simp [checks]

private theorem card_checks_true (p : List Bool) :
    (checks (true :: p)).card = (checks p).card + 1 := by
  simp only [checks, ↓reduceIte]
  exact Finset.card_insert_of_notMem fun h ↦ lt_irrefl _ (length_lt_of_mem_checks h)

private theorem not_isResistant_iff (u : ℝ) (ξ : Coins) (i : ℕ) :
    ∀ p : List Bool, ¬ IsResistant u ξ i p ↔ ∀ q ∈ checks p, u ≤ ((ξ (i, q) : I) : ℝ)
  | [] => by simp [IsResistant, checks]
  | x :: p => by
      rw [IsResistant, not_or, not_isResistant_iff u ξ i p]
      cases x
      · simp [checks]
      · simp [checks, Mutates, and_comm]

private theorem coinLaw_not_isResistant {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (p : List Bool) :
    coinLaw {ξ | ¬ IsResistant u ξ 0 p} = ENNReal.ofReal (1 - u) ^ (checks p).card := by
  have hset : {ξ : Coins | ¬ IsResistant u ξ 0 p} =
      Set.pi (((checks p).image fun q ↦ ((0 : ℕ), q) : Finset Cell) : Set Cell)
        fun _ ↦ Ici (⟨u, hu0, hu1⟩ : I) := by
    ext ξ
    rw [Set.mem_pi]
    change ¬ IsResistant u ξ 0 p ↔ _
    rw [not_isResistant_iff]
    constructor
    · intro h c hc
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
      exact h q hq
    · intro h q hq
      exact h _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨q, hq, rfl⟩))
  rw [hset, coinLaw, Measure.infinitePi_pi, Finset.prod_const,
    Finset.card_image_of_injective _ (fun q q' h ↦ (Prod.mk.inj h).2), unitInterval.volume_Ici]
  exact fun _ _ ↦ measurableSet_Ici

/-! ### Summing over the cells -/

private theorem sum_lists (w : ℝ≥0∞) :
    ∀ k : ℕ, ∑ p ∈ lists k, w ^ (checks p).card = (1 + w) ^ k
  | 0 => by simp [lists, checks]
  | k + 1 => by
      rw [lists, Finset.sum_union, Finset.sum_image (fun _ _ _ _ h ↦ List.cons_injective h),
        Finset.sum_image (fun _ _ _ _ h ↦ List.cons_injective h)]
      · simp only [card_checks_false, card_checks_true, pow_succ, ← Finset.sum_mul,
          sum_lists w k]
        ring
      · rw [Finset.disjoint_left]
        intro a h1 h2
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨a', _, h⟩ := Finset.mem_image.1 h2
        simp at h

private theorem tsum_noiseLaw_isAlive_mul {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    {t : ℝ} (ht : 0 ≤ t) (m : ℝ≥0) {u : ℝ} (hu1 : u ≤ 1) :
    ∑' p : List Bool, noiseLaw m {ω | IsAlive 1 b d ω t (0, p)} *
        ENNReal.ofReal (1 - u) ^ (checks p).card =
      ENNReal.ofReal (Real.exp ((b - d - u * b) * t)) := by
  have hg : ∀ k, ∑ p ∈ lists k, ENNReal.ofReal (1 - u) ^ (checks p).card =
      ENNReal.ofReal (2 - u) ^ k := fun k ↦ by
    rw [sum_lists, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith)]
    congr 2
    ring
  rw [tsum_noiseLaw_isAlive_mul_weight hb hd hbd ht m zero_lt_one _ (by linarith) hg]
  congr 2
  ring

/-! ### Expected counts -/

private theorem tsum_cell {f : Cell → ℝ≥0∞} (hf : ∀ i p, i ≠ 0 → f (i, p) = 0) :
    ∑' c, f c = ∑' p, f (0, p) := by
  rw [tsum_prod']
  exact tsum_eq_single 0 fun i hi ↦ (tsum_congr fun p ↦ hf i p hi).trans tsum_zero

private theorem tsum_noiseLaw_isAlive {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    {t : ℝ} (ht : 0 ≤ t) (m : ℝ≥0) :
    ∑' p : List Bool, noiseLaw m {ω | IsAlive 1 b d ω t (0, p)} =
      ENNReal.ofReal (Real.exp ((b - d) * t)) := by
  have h := tsum_noiseLaw_isAlive_mul hb hd hbd ht m (u := 0) zero_le_one
  simpa only [sub_zero, ENNReal.ofReal_one, one_pow, mul_one, zero_mul] using h

/-- The sensitive cells alive at time `t`. -/
private def sensSet (b d u t : ℝ) (ω : Noise × Coins) : Set Cell :=
  {c | IsAlive 1 b d ω.1 t c ∧ ¬ IsResistant u ω.2 c.1 c.2}

/-- The resistant cells alive at time `t`. -/
private def resSet (b d u t : ℝ) (ω : Noise × Coins) : Set Cell :=
  {c | IsAlive 1 b d ω.1 t c ∧ IsResistant u ω.2 c.1 c.2}

private theorem measurableSet_sensSet (b d u t : ℝ) (c : Cell) :
    MeasurableSet {ω | c ∈ sensSet b d u t ω} :=
  ((measurableSet_isAlive 1 b d t c).preimage measurable_fst).inter
    ((measurableSet_isResistant u c.1 c.2).compl.preimage measurable_snd)

private theorem measurableSet_resSet (b d u t : ℝ) (c : Cell) :
    MeasurableSet {ω | c ∈ resSet b d u t ω} :=
  ((measurableSet_isAlive 1 b d t c).preimage measurable_fst).inter
    ((measurableSet_isResistant u c.1 c.2).preimage measurable_snd)

private theorem modelLaw_sensSet_eq_zero (b d u t : ℝ) {i : ℕ} (p : List Bool) (hi : i ≠ 0) :
    modelLaw {ω | (i, p) ∈ sensSet b d u t ω} = 0 := by
  have : {ω | (i, p) ∈ sensSet b d u t ω} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ hi ?_
    have h : IsBorn 1 b d ω.1 i p := hω.1.1.1
    exact Nat.lt_one_iff.1 (isBorn_lt h)
  rw [this, measure_empty]

private theorem modelLaw_resSet_eq_zero (b d u t : ℝ) {i : ℕ} (p : List Bool) (hi : i ≠ 0) :
    modelLaw {ω | (i, p) ∈ resSet b d u t ω} = 0 := by
  have : {ω | (i, p) ∈ resSet b d u t ω} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ hi ?_
    have h : IsBorn 1 b d ω.1 i p := hω.1.1.1
    exact Nat.lt_one_iff.1 (isBorn_lt h)
  rw [this, measure_empty]

private theorem modelLaw_sensSet (b d u t : ℝ) {u0 : 0 ≤ u} {u1 : u ≤ 1} (p : List Bool) :
    modelLaw {ω | (0, p) ∈ sensSet b d u t ω} =
      noiseLaw 0 {ω | IsAlive 1 b d ω t (0, p)} * ENNReal.ofReal (1 - u) ^ (checks p).card := by
  have hset : {ω | (0, p) ∈ sensSet b d u t ω} =
      {ω | IsAlive 1 b d ω t (0, p)} ×ˢ {ξ | ¬ IsResistant u ξ 0 p} := rfl
  rw [hset, modelLaw, Measure.prod_prod, coinLaw_not_isResistant u0 u1]

private theorem modelLaw_resSet (b d u t : ℝ) {u0 : 0 ≤ u} {u1 : u ≤ 1} (p : List Bool) :
    modelLaw {ω | (0, p) ∈ resSet b d u t ω} =
      noiseLaw 0 {ω | IsAlive 1 b d ω t (0, p)} -
        noiseLaw 0 {ω | IsAlive 1 b d ω t (0, p)} * ENNReal.ofReal (1 - u) ^ (checks p).card := by
  have hset : {ω | (0, p) ∈ resSet b d u t ω} =
      {ω | IsAlive 1 b d ω t (0, p)} ×ˢ {ξ | IsResistant u ξ 0 p} := rfl
  have hcompl : {ξ : Coins | IsResistant u ξ 0 p} = {ξ | ¬ IsResistant u ξ 0 p}ᶜ := by
    ext ξ
    exact not_not.symm
  have hc : coinLaw {ξ | IsResistant u ξ 0 p} = 1 - ENNReal.ofReal (1 - u) ^ (checks p).card := by
    rw [hcompl, prob_compl_eq_one_sub (show MeasurableSet {ξ : Coins | ¬ IsResistant u ξ 0 p}
      from (measurableSet_isResistant u 0 p).compl), coinLaw_not_isResistant u0 u1]
  rw [hset, modelLaw, Measure.prod_prod, hc, ENNReal.mul_sub (fun _ _ ↦ measure_ne_top _ _),
    mul_one]

/-- **Mean number of sensitive cells.** Let `0 ≤ b`, `0 ≤ d`, `0 < b + d`, `0 ≤ u ≤ 1` and
`0 ≤ t`. Then the expected number of sensitive cells alive at time `t` is
`E[S(t)] = e^{(b - d - u b) t}`.

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), main text (branching-process model of
pre-existing KRAS mutations) and Supplementary Appendix §§1.1, 2 and 4; Y. Iwasa, M. A. Nowak, F.
Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566,
<https://doi.org/10.1534/genetics.105.049791>, abstract (mean number of resistant cells at detection
size `M`). -/
theorem integral_sensitiveCount {b d u t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) :
    ∫ ω, (sensitiveCount b d u t ω : ℝ) ∂modelLaw = Real.exp ((b - d - u * b) * t) := by
  have hsum : ∑' c, modelLaw {ω | c ∈ sensSet b d u t ω} =
      ENNReal.ofReal (Real.exp ((b - d - u * b) * t)) := by
    rw [tsum_cell (f := fun c ↦ modelLaw {ω | c ∈ sensSet b d u t ω})
      fun i p hi ↦ modelLaw_sensSet_eq_zero b d u t p hi,
      ← tsum_noiseLaw_isAlive_mul hb hd hbd ht 0 hu1]
    exact tsum_congr fun p ↦ modelLaw_sensSet b d u t (u0 := hu0) (u1 := hu1) p
  exact (integral_ncard_eq (measurableSet_sensSet b d u t) (Real.exp_pos _).le hsum).2

/-- **Mean number of resistant cells.** Let `0 ≤ b`, `0 ≤ d`, `0 < b + d`, `0 ≤ u ≤ 1` and
`0 ≤ t`. Then the expected number of resistant cells alive at time `t` is
`E[R(t)] = e^{(b - d) t} - e^{(b - d - u b) t}`.

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), main text (branching-process model of
pre-existing KRAS mutations) and Supplementary Appendix §§1.1, 2 and 4; Y. Iwasa, M. A. Nowak, F.
Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566,
<https://doi.org/10.1534/genetics.105.049791>, abstract (mean number of resistant cells at detection
size `M`). -/
theorem integral_resistantCount {b d u t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) :
    ∫ ω, (resistantCount b d u t ω : ℝ) ∂modelLaw =
      Real.exp ((b - d) * t) - Real.exp ((b - d - u * b) * t) := by
  have hle : Real.exp ((b - d - u * b) * t) ≤ Real.exp ((b - d) * t) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg hu0 hb])
  have hw1 : ENNReal.ofReal (1 - u) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
  have hsum : ∑' c, modelLaw {ω | c ∈ resSet b d u t ω} =
      ENNReal.ofReal (Real.exp ((b - d) * t) - Real.exp ((b - d - u * b) * t)) := by
    rw [tsum_cell (f := fun c ↦ modelLaw {ω | c ∈ resSet b d u t ω})
      fun i p hi ↦ modelLaw_resSet_eq_zero b d u t p hi]
    refine (tsum_congr fun p ↦ modelLaw_resSet b d u t (u0 := hu0) (u1 := hu1) p).trans ?_
    have hfin : ∑' p : List Bool, noiseLaw 0 {ω | IsAlive 1 b d ω t (0, p)} *
        ENNReal.ofReal (1 - u) ^ (checks p).card ≠ ⊤ := by
      rw [tsum_noiseLaw_isAlive_mul hb hd hbd ht 0 hu1]
      exact ENNReal.ofReal_ne_top
    have hadd : ∑' p : List Bool, (noiseLaw 0 {ω | IsAlive 1 b d ω t (0, p)} -
          noiseLaw 0 {ω | IsAlive 1 b d ω t (0, p)} * ENNReal.ofReal (1 - u) ^ (checks p).card) +
        ∑' p : List Bool, noiseLaw 0 {ω | IsAlive 1 b d ω t (0, p)} *
          ENNReal.ofReal (1 - u) ^ (checks p).card =
        ∑' p : List Bool, noiseLaw 0 {ω | IsAlive 1 b d ω t (0, p)} := by
      rw [← tsum_add]
      exact tsum_congr fun p ↦ tsub_add_cancel_of_le
        (mul_le_of_le_one_right' (pow_le_one₀ (by positivity) hw1))
    rw [ENNReal.eq_sub_of_add_eq hfin hadd, tsum_noiseLaw_isAlive hb hd hbd ht 0,
      tsum_noiseLaw_isAlive_mul hb hd hbd ht 0 hu1, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  exact (integral_ncard_eq (measurableSet_resSet b d u t) (sub_nonneg.2 hle) hsum).2

/-- **Mutant inflow integral.** For all real `u`, `b`, `r` and `t`,
`∫_0^t u b e^{r s} e^{r (t - s)} ds = u b t e^{r t}`: resistant cells created at rate
`u b e^{r s}`, each with expected progeny `e^{r (t - s)}` at time `t`.

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), main text (branching-process model of
pre-existing KRAS mutations) and Supplementary Appendix §§1.1, 2 and 4; Y. Iwasa, M. A. Nowak, F.
Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566,
<https://doi.org/10.1534/genetics.105.049791>, abstract (mean number of resistant cells at detection
size `M`). -/
theorem integral_mutationInflow (u b r t : ℝ) :
    ∫ s in (0 : ℝ)..t, u * b * Real.exp (r * s) * Real.exp (r * (t - s)) =
      u * b * t * Real.exp (r * t) := by
  have h : ∀ s, u * b * Real.exp (r * s) * Real.exp (r * (t - s)) =
      u * b * Real.exp (r * t) := by
    intro s
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  simp_rw [h]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **Resistant mean as an inflow integral.** Let `0 ≤ b`, `0 ≤ d`, `0 < b + d`,
`0 ≤ u ≤ 1` and `0 ≤ t`. Then `E[R(t)] = ∫_0^t u b E[S(s)] e^{(b - d) (t - s)} ds`: resistant
cells are created at expected rate `u b E[S(s)]` and grow with mean factor `e^{(b - d) (t - s)}`.

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), main text (branching-process model of
pre-existing KRAS mutations) and Supplementary Appendix §§1.1, 2 and 4; Y. Iwasa, M. A. Nowak, F.
Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566,
<https://doi.org/10.1534/genetics.105.049791>, abstract (mean number of resistant cells at detection
size `M`). -/
theorem integral_resistantCount_eq_integral {b d u t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hbd : 0 < b + d) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) :
    ∫ ω, (resistantCount b d u t ω : ℝ) ∂modelLaw =
      ∫ s in (0 : ℝ)..t, u * b * (∫ ω, (sensitiveCount b d u s ω : ℝ) ∂modelLaw) *
        Real.exp ((b - d) * (t - s)) := by
  rw [integral_resistantCount hb hd hbd hu0 hu1 ht]
  have hcongr : EqOn (fun s ↦ u * b * (∫ ω, (sensitiveCount b d u s ω : ℝ) ∂modelLaw) *
      Real.exp ((b - d) * (t - s)))
      (fun s ↦ u * b * Real.exp ((b - d) * t) * Real.exp (-(u * b) * s)) (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    simp only
    have hee : ∀ x y : ℝ, u * b * Real.exp x * Real.exp y = u * b * Real.exp (x + y) :=
      fun x y ↦ by rw [mul_assoc, ← Real.exp_add]
    rw [integral_sensitiveCount hb hd hbd hu0 hu1 hs.1, hee, hee]
    ring_nf
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt
      (fun s ↦ -(Real.exp ((b - d) * t) * Real.exp (-(u * b) * s)))
      (u * b * Real.exp ((b - d) * t) * Real.exp (-(u * b) * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun s ↦ -(u * b) * s) (-(u * b)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(u * b))
    convert ((h1.exp).const_mul (Real.exp ((b - d) * t))).neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s ↦
      u * b * Real.exp ((b - d) * t) * Real.exp (-(u * b) * s)).intervalIntegrable _ _)]
  rw [show (b - d - u * b) * t = (b - d) * t + -(u * b) * t by ring, Real.exp_add]
  simp only [mul_zero, Real.exp_zero, mul_one]
  ring

/-- **Upper first-order bound on the resistant mean.** Let `0 ≤ b`, `0 ≤ d`, `0 < b + d`,
`0 ≤ u ≤ 1` and `0 ≤ t`. Then `E[R(t)] ≤ u b t e^{(b - d) t}`.

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), main text (branching-process model of
pre-existing KRAS mutations) and Supplementary Appendix §§1.1, 2 and 4; Y. Iwasa, M. A. Nowak, F.
Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566,
<https://doi.org/10.1534/genetics.105.049791>, abstract (mean number of resistant cells at detection
size `M`). -/
theorem integral_resistantCount_le {b d u t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) :
    ∫ ω, (resistantCount b d u t ω : ℝ) ∂modelLaw ≤ u * b * t * Real.exp ((b - d) * t) := by
  rw [integral_resistantCount hb hd hbd hu0 hu1 ht,
    show (b - d - u * b) * t = (b - d) * t + -(u * b * t) by ring, Real.exp_add]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(u * b * t)))
    (Real.exp_pos ((b - d) * t)).le
  nlinarith [h]

/-- **Lower first-order bound on the resistant mean.** Let `0 ≤ b`, `0 ≤ d`, `0 < b + d`,
`0 ≤ u ≤ 1` and `0 ≤ t`. Then `u b t e^{(b - d - u b) t} ≤ E[R(t)]`.

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), main text (branching-process model of
pre-existing KRAS mutations) and Supplementary Appendix §§1.1, 2 and 4; Y. Iwasa, M. A. Nowak, F.
Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566,
<https://doi.org/10.1534/genetics.105.049791>, abstract (mean number of resistant cells at detection
size `M`). -/
theorem le_integral_resistantCount {b d u t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht : 0 ≤ t) :
    u * b * t * Real.exp ((b - d - u * b) * t) ≤ ∫ ω, (resistantCount b d u t ω : ℝ) ∂modelLaw := by
  rw [integral_resistantCount hb hd hbd hu0 hu1 ht,
    show (b - d - u * b) * t = (b - d) * t + -(u * b * t) by ring, Real.exp_add]
  have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u * b * t))
    (Real.exp_pos (-(u * b * t))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have h := mul_le_mul_of_nonneg_left hmul (Real.exp_pos ((b - d) * t)).le
  nlinarith [h]

/-- **First-order limit of the resistant mean.** Let `0 < b`, `0 ≤ d` and `0 < t`. Then
`E[R(t)] / (u b t e^{(b - d) t})` tends to `1` as the mutation probability `u` decreases to
`0` (`u → 0⁺`).

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), main text (branching-process model of
pre-existing KRAS mutations) and Supplementary Appendix §§1.1, 2 and 4; Y. Iwasa, M. A. Nowak, F.
Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566,
<https://doi.org/10.1534/genetics.105.049791>, abstract (mean number of resistant cells at detection
size `M`). -/
theorem tendsto_integral_resistantCount_div {b d t : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (ht : 0 < t) :
    Tendsto (fun u ↦ (∫ ω, (resistantCount b d u t ω : ℝ) ∂modelLaw) /
      (u * b * t * Real.exp ((b - d) * t))) (𝓝[>] 0) (𝓝 1) := by
  have hbd : 0 < b + d := by linarith
  have hlow : Tendsto (fun u : ℝ ↦ Real.exp (-(u * b * t))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun u : ℝ ↦ Real.exp (-(u * b * t)) := by fun_prop
    have := hc.tendsto 0
    simp only [zero_mul, neg_zero, Real.exp_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
    have hD : 0 < u * b * t * Real.exp ((b - d) * t) := by
      have := hu.1
      positivity
    rw [le_div_iff₀ hD]
    have h := le_integral_resistantCount hb.le hd hbd hu.1.le hu.2.le ht.le
    rw [show (b - d - u * b) * t = (b - d) * t + -(u * b * t) by ring, Real.exp_add] at h
    calc Real.exp (-(u * b * t)) * (u * b * t * Real.exp ((b - d) * t))
        = u * b * t * (Real.exp ((b - d) * t) * Real.exp (-(u * b * t))) := by ring
      _ ≤ _ := h
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
    have hD : 0 < u * b * t * Real.exp ((b - d) * t) := by
      have := hu.1
      positivity
    rw [div_le_one hD]
    exact integral_resistantCount_le hb.le hd hbd hu.1.le hu.2.le ht.le

/-- **First-order resistant number at detection.** Let `0 ≤ d < b`, `1 < M` and
`T = (ln M) / (b - d)`. Then for every real `u`, the first-order value `u b T e^{(b - d) T}` is
the inflow integral `∫_0^T u b e^{(b - d) s} e^{(b - d) (T - s)} ds`, and

`u b T e^{(b - d) T} = u b M ln M / (b - d) = u M ln M / (1 - d / b)`.

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), main text (branching-process model of
pre-existing KRAS mutations) and Supplementary Appendix §§1.1, 2 and 4; Y. Iwasa, M. A. Nowak, F.
Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566,
<https://doi.org/10.1534/genetics.105.049791>, abstract (mean number of resistant cells at detection
size `M`). -/
theorem integral_mutationInflow_at_detection {b d M T : ℝ} (hd : 0 ≤ d) (hdb : d < b)
    (hM : 1 < M) (hT : T = Real.log M / (b - d)) (u : ℝ) :
    ∫ s in (0 : ℝ)..T, u * b * Real.exp ((b - d) * s) * Real.exp ((b - d) * (T - s)) =
        u * b * T * Real.exp ((b - d) * T) ∧
      u * b * T * Real.exp ((b - d) * T) = u * b * M * Real.log M / (b - d) ∧
      u * b * M * Real.log M / (b - d) = u * M * Real.log M / (1 - d / b) := by
  have hb : 0 < b := hd.trans_lt hdb
  have hr : 0 < b - d := sub_pos.2 hdb
  have hexpT : Real.exp ((b - d) * T) = M := by
    rw [hT, mul_div_cancel₀ _ hr.ne', Real.exp_log (by linarith)]
  refine ⟨integral_mutationInflow u b (b - d) T, ?_, ?_⟩
  · rw [hexpT, hT]
    field_simp
  · rw [one_sub_div hb.ne']
    field_simp

/-- **Resistant mean at detection: bound and first-order limit.** Let `0 ≤ d < b`, `1 < M`,
`T = (ln M) / (b - d)`, and let `m` be any mean of the Poisson coordinate of the cell noise.
Then:

* the expected number of cells alive at time `T` is `M`;
* for `0 ≤ u ≤ 1`, `E[R(T)] ≤ u M ln M / (1 - d / b)`;
* `E[R(T)] / (u M ln M / (1 - d / b))` tends to `1` as `u` decreases to `0`.

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), main text (branching-process model of
pre-existing KRAS mutations) and Supplementary Appendix §§1.1, 2 and 4; Y. Iwasa, M. A. Nowak, F.
Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566,
<https://doi.org/10.1534/genetics.105.049791>, abstract (mean number of resistant cells at detection
size `M`). -/
theorem integral_resistantCount_at_detection {b d M T : ℝ} (hd : 0 ≤ d) (hdb : d < b)
    (hM : 1 < M) (hT : T = Real.log M / (b - d)) (m : ℝ≥0) :
    ∫ ω, (popSize 1 b d T ω : ℝ) ∂noiseLaw m = M ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ∫ ω, (resistantCount b d u T ω : ℝ) ∂modelLaw ≤ u * M * Real.log M / (1 - d / b)) ∧
    Tendsto (fun u ↦ (∫ ω, (resistantCount b d u T ω : ℝ) ∂modelLaw) /
      (u * M * Real.log M / (1 - d / b))) (𝓝[>] 0) (𝓝 1) := by
  have hb : 0 < b := hd.trans_lt hdb
  have hr : 0 < b - d := sub_pos.2 hdb
  have hbd : 0 < b + d := by linarith
  have hlog : 0 < Real.log M := Real.log_pos hM
  have hT0 : 0 < T := by rw [hT]; positivity
  have hexpT : Real.exp ((b - d) * T) = M := by
    rw [hT, mul_div_cancel₀ _ hr.ne', Real.exp_log (by linarith)]
  have hkey : ∀ u : ℝ, u * b * T * Real.exp ((b - d) * T) = u * M * Real.log M / (1 - d / b) :=
    fun u ↦ by
      obtain ⟨-, h2, h3⟩ := integral_mutationInflow_at_detection hd hdb hM hT u
      rw [h2, h3]
  refine ⟨?_, fun u hu0 hu1 ↦ ?_, ?_⟩
  · rw [(integral_popSize m 1 hb.le hd hbd hT0.le).2, hexpT, Nat.cast_one, one_mul]
  · rw [← hkey]
    exact integral_resistantCount_le hb.le hd hbd hu0 hu1 hT0.le
  · exact (tendsto_integral_resistantCount_div hb hd hT0).congr fun u ↦ by rw [hkey]

end Domains.Biology.CancerGenomics.PreexistingResistance
