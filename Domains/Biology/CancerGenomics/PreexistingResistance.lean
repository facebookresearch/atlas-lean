/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BirthDeathTumourTree
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.Distributions.PoissonGamma
import MathlibExt.Probability.Process.PoissonProcess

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

* `E[S(t) + R(t)] = e^{(b - d) t}` (`integral_popSize`, for the cell forest alone);
* `E[S(t)] = e^{(b - d - u b) t}` (`integral_sensitiveCount`);
* `E[R(t)] = e^{(b - d) t} - e^{(b - d - u b) t}` (`integral_resistantCount`), which equals
  `∫_0^t u b E[S(s)] e^{(b - d) (t - s)} ds` (`integral_resistantCount_eq_integral`);
* `u b t e^{(b - d - u b) t} ≤ E[R(t)] ≤ u b t e^{(b - d) t}` (`le_integral_resistantCount`,
  `integral_resistantCount_le`).

For `0 < b`, `0 ≤ d` and `0 < t`, the ratio `E[R(t)] / (u b t e^{(b - d) t})` tends to `1` as
`u → 0⁺` (`tendsto_integral_resistantCount_div`). For all real `u`, `b`, `r` and `t`,
`∫_0^t u b e^{r s} e^{r (t - s)} ds = u b t e^{r t}` (`integral_mutationInflow`).

At the time `T = (ln M) / (b - d)`, for `0 ≤ d < b` and `1 < M`
(`expected_preexisting_resistant_cells`):

* `E[S(T) + R(T)] = M`;
* `∫_0^T u b e^{(b - d) s} e^{(b - d) (T - s)} ds = u b M ln M / (b - d)` and
  `u b M ln M / (b - d) = u M ln M / (1 - d / b)` for every real `u`;
* `E[R(T)] ≤ u M ln M / (1 - d / b)` for `0 ≤ u ≤ 1`;
* `E[R(T)] / (u M ln M / (1 - d / b))` tends to `1` as `u → 0⁺`.

## Main definitions

* `Coins`, `coinLaw`: the mutation coins and their law.
* `Mutates`, `IsResistant`: resistance mutations at divisions and resistant potential cells.
* `modelLaw`: the law of the cell noise and the coins together.
* `sensitiveCount`, `resistantCount`: `S(t)` and `R(t)`.

## Implementation notes

The probability space is `Noise × Coins` with `modelLaw = noiseLaw 0 ⊗ coinLaw`; the Poisson
coordinate of the cell noise is not used. The counts use `Set.ncard`, which is `0` on infinite
sets. The expectations are computed cell by cell: the cell at depth `k` of the founder's line is
alive at time `t` with probability `q^k e^{-λ t} (λ t)^k / k!`, where `q = b / (b + d)` and
`λ = b + d` (its `k` ancestors divide, and `k` independent exponential lifetimes sum to at most
`t` while `k + 1` of them sum to more than `t`, by
`ProbabilityTheory.PoissonProcess.hasLaw_arrivalTime` and
`ProbabilityTheory.gammaMeasure_real_Ioi_poissonCDF`), and it is sensitive, independently, with
probability `(1 - u)^j`, where `j` is the number of `true` choices on its line.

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

private theorem measurable_lifetime (b d : ℝ) (c : Cell) :
    Measurable fun ω : Noise ↦ lifetime b d ω c :=
  ((Real.measurable_log.comp (measurable_subtype_coe.comp
    (measurable_fst.comp (measurable_pi_apply c)))).neg).div_const _

private theorem measurable_birthTime (b d : ℝ) (i : ℕ) :
    ∀ p : List Bool, Measurable fun ω : Noise ↦ birthTime b d ω i p
  | [] => measurable_const
  | _ :: p => (measurable_birthTime b d i p).add (measurable_lifetime b d (i, p))

private theorem measurableSet_isBorn (N₀ : ℕ) (b d : ℝ) (i : ℕ) :
    ∀ p : List Bool, MeasurableSet {ω : Noise | IsBorn N₀ b d ω i p}
  | [] => MeasurableSet.const _
  | _ :: p => (measurableSet_isBorn N₀ b d i p).inter
      (measurableSet_lt (measurable_subtype_coe.comp (measurable_fst.comp
        (measurable_snd.comp (measurable_pi_apply (i, p))))) measurable_const)

private theorem measurableSet_isAlive (N₀ : ℕ) (b d t : ℝ) (c : Cell) :
    MeasurableSet {ω : Noise | IsAlive N₀ b d ω t c} :=
  ((measurableSet_isBorn N₀ b d c.1 c.2).inter
    (measurableSet_le (measurable_birthTime b d c.1 c.2) measurable_const)).inter
    (measurableSet_lt measurable_const
      ((measurable_birthTime b d c.1 c.2).add (measurable_lifetime b d c)))

private theorem measurableSet_isResistant (u : ℝ) (i : ℕ) :
    ∀ p : List Bool, MeasurableSet {ξ : Coins | IsResistant u ξ i p}
  | [] => MeasurableSet.const False
  | x :: p => (measurableSet_isResistant u i p).union ((MeasurableSet.const (x = true)).inter
      (measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply (i, p)))
        measurable_const))

private theorem isBorn_lt {N₀ : ℕ} {b d : ℝ} {ω : Noise} {i : ℕ} :
    ∀ {p : List Bool}, IsBorn N₀ b d ω i p → i < N₀
  | [], h => h
  | _ :: _, h => isBorn_lt h.1

/-! ### Exponential lifetimes and the Erlang window -/

private theorem measurable_negLog (r : ℝ) : Measurable fun x : I ↦ -Real.log (x : ℝ) / r :=
  ((Real.measurable_log.comp measurable_subtype_coe).neg).div_const _

private theorem hasLaw_negLog {r : ℝ} (hr : 0 < r) :
    HasLaw (fun x : I ↦ -Real.log (x : ℝ) / r) (expMeasure r) volume := by
  have := isProbabilityMeasure_expMeasure hr
  refine ⟨(measurable_negLog r).aemeasurable, Measure.ext_of_Iic _ _ fun y ↦ ?_⟩
  rw [Measure.map_apply (measurable_negLog r) measurableSet_Iic, ← ofReal_cdf,
    cdf_expMeasure_eq hr]
  by_cases hy : 0 ≤ y
  · simp only [hy, ↓reduceIte]
    have he0 : 0 < Real.exp (-(r * y)) := Real.exp_pos _
    have he1 : Real.exp (-(r * y)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    let e' : I := ⟨Real.exp (-(r * y)), he0.le, he1⟩
    have hsub1 : Ici e' ⊆ (fun x : I ↦ -Real.log (x : ℝ) / r) ⁻¹' Iic y := by
      intro x hx
      have hx' : Real.exp (-(r * y)) ≤ (x : ℝ) := hx
      have hlog := (Real.le_log_iff_exp_le (he0.trans_le hx')).2 hx'
      change -Real.log (x : ℝ) / r ≤ y
      rw [div_le_iff₀ hr]
      linarith
    have hsub2 : (fun x : I ↦ -Real.log (x : ℝ) / r) ⁻¹' Iic y ⊆ Ici e' ∪ {0} := by
      intro x hx
      change -Real.log (x : ℝ) / r ≤ y at hx
      rcases eq_or_lt_of_le x.2.1 with h0 | hpos
      · exact Or.inr (Subtype.ext h0.symm)
      · refine Or.inl ?_
        change Real.exp (-(r * y)) ≤ (x : ℝ)
        rw [div_le_iff₀ hr] at hx
        exact (Real.le_log_iff_exp_le hpos).1 (by linarith)
    have h0 : volume ({0} : Set I) = 0 := by
      rw [← Icc_self, unitInterval.volume_Icc _ _, sub_self, ENNReal.ofReal_zero]
    have hIci : volume (Ici e') = ENNReal.ofReal (1 - Real.exp (-(r * y))) :=
      unitInterval.volume_Ici _
    apply le_antisymm
    · calc volume ((fun x : I ↦ -Real.log (x : ℝ) / r) ⁻¹' Iic y)
          ≤ volume (Ici e' ∪ {0}) := measure_mono hsub2
        _ ≤ volume (Ici e') + volume ({0} : Set I) := measure_union_le _ _
        _ = ENNReal.ofReal (1 - Real.exp (-(r * y))) := by rw [h0, add_zero, hIci]
    · rw [← hIci]
      exact measure_mono hsub1
  · simp only [hy, ↓reduceIte, ENNReal.ofReal_zero]
    have hempty : (fun x : I ↦ -Real.log (x : ℝ) / r) ⁻¹' Iic y = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
      change -Real.log (x : ℝ) / r ≤ y at hx
      have : 0 ≤ -Real.log (x : ℝ) / r :=
        div_nonneg (neg_nonneg.2 (Real.log_nonpos x.2.1 x.2.2)) hr.le
      linarith
    rw [hempty, measure_empty]

private theorem measure_arrival_window {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
        {x | PoissonProcess.arrivalTime (fun n (x : ℕ → I) ↦ -Real.log (x n : ℝ) / r) k x ≤ t ∧
          t < PoissonProcess.arrivalTime (fun n (x : ℕ → I) ↦ -Real.log (x n : ℝ) / r)
            (k + 1) x} =
      ENNReal.ofReal (Real.exp (-(r * t)) * (r * t) ^ k / k.factorial) := by
  set P := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  set T : ℕ → (ℕ → I) → ℝ := fun n x ↦ -Real.log (x n : ℝ) / r with hTdef
  have hr' : (0 : ℝ≥0) < ⟨r, hr.le⟩ := hr
  have hT : ∀ n, HasLaw (T n) (expMeasure ((⟨r, hr.le⟩ : ℝ≥0) : ℝ)) P := fun n ↦
    (hasLaw_negLog hr).comp
      ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  have hind : iIndepFun T P :=
    iIndepFun_infinitePi (X := fun _ (x : I) ↦ -Real.log (x : ℝ) / r) fun _ ↦ measurable_negLog r
  have hS : ∀ n, HasLaw (PoissonProcess.arrivalTime T (n + 1)) (gammaMeasure (n + 1) r) P :=
    fun n ↦ PoissonProcess.hasLaw_arrivalTime hr' hT hind n
  have hTnn : ∀ n x, 0 ≤ T n x := fun n x ↦
    div_nonneg (neg_nonneg.2 (Real.log_nonpos (x n).2.1 (x n).2.2)) hr.le
  have hmeasS : ∀ n, Measurable (PoissonProcess.arrivalTime T n) := fun n ↦
    Finset.measurable_sum _ fun i _ ↦ (measurable_negLog r).comp (measurable_pi_apply i)
  have htail : ∀ n, P {x | t < PoissonProcess.arrivalTime T (n + 1) x} =
      ENNReal.ofReal (poissonCDF (r * t) n) := fun n ↦ by
    have := isProbabilityMeasure_gammaMeasure (show 0 < (n : ℝ) + 1 by positivity) hr
    calc P {x | t < PoissonProcess.arrivalTime T (n + 1) x}
        = gammaMeasure (n + 1) r (Ioi t) := by
          rw [← (hS n).map_eq, Measure.map_apply (hmeasS _) measurableSet_Ioi]
          rfl
      _ = ENNReal.ofReal ((gammaMeasure (n + 1) r).real (Ioi t)) :=
          (ofReal_measureReal (measure_ne_top _ _)).symm
      _ = _ := by rw [gammaMeasure_real_Ioi_poissonCDF n hr ht]
  have hsub : ∀ x, PoissonProcess.arrivalTime T k x ≤ PoissonProcess.arrivalTime T (k + 1) x :=
    fun x ↦ by rw [PoissonProcess.arrivalTime_succ]; linarith [hTnn k x]
  have hset : {x | PoissonProcess.arrivalTime T k x ≤ t ∧
      t < PoissonProcess.arrivalTime T (k + 1) x} =
      {x | t < PoissonProcess.arrivalTime T (k + 1) x} \
        {x | t < PoissonProcess.arrivalTime T k x} := by
    ext x
    exact ⟨fun h ↦ ⟨h.2, not_lt.2 h.1⟩, fun h ↦ ⟨not_lt.1 h.2, h.1⟩⟩
  change P {x | PoissonProcess.arrivalTime T k x ≤ t ∧
      t < PoissonProcess.arrivalTime T (k + 1) x} = _
  rw [hset, measure_sdiff (fun x hx ↦ lt_of_lt_of_le hx (hsub x))
    (measurableSet_lt measurable_const (hmeasS k)).nullMeasurableSet (measure_ne_top _ _),
    htail k]
  cases k with
  | zero =>
    have hemp : {x | t < PoissonProcess.arrivalTime T 0 x} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
      change t < PoissonProcess.arrivalTime T 0 x at hx
      rw [PoissonProcess.arrivalTime_zero] at hx
      linarith
    rw [hemp, measure_empty, tsub_zero, poissonCDF_zero_right]
    simp
  | succ n =>
    rw [htail n, ← ENNReal.ofReal_sub _ (poissonCDF_pos (by positivity) n).le]
    congr 1
    simp only [poissonCDF]
    rw [Finset.sum_range_succ _ (n + 1), add_sub_cancel_left]

/-! ### The probability that a potential cell is alive -/

/-- The ancestor of `p` at depth `j`: the last `j` daughter choices of `p`. -/
private def anc (p : List Bool) (j : ℕ) : List Bool := p.drop (p.length - j)

private theorem length_anc {p : List Bool} {j : ℕ} (hj : j ≤ p.length) :
    (anc p j).length = j := by
  simp only [anc, List.length_drop]
  omega

private theorem anc_cons {x : Bool} {p : List Bool} {j : ℕ} (hj : j ≤ p.length) :
    anc (x :: p) j = anc p j := by
  simp only [anc, List.length_cons]
  rw [show p.length + 1 - j = (p.length - j) + 1 by omega, List.drop_succ_cons]

private theorem anc_self (p : List Bool) : anc p p.length = p := by
  simp [anc]

private theorem birthTime_eq_sum (b d : ℝ) (ω : Noise) (i : ℕ) :
    ∀ p : List Bool,
      birthTime b d ω i p = ∑ j ∈ Finset.range p.length, lifetime b d ω (i, anc p j)
  | [] => by simp [birthTime]
  | x :: p => by
      rw [birthTime, birthTime_eq_sum b d ω i p, List.length_cons, Finset.sum_range_succ,
        anc_cons le_rfl, anc_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [anc_cons (Finset.mem_range.1 hj).le]

private theorem isBorn_iff (N₀ : ℕ) (b d : ℝ) (ω : Noise) (i : ℕ) :
    ∀ p : List Bool,
      IsBorn N₀ b d ω i p ↔ i < N₀ ∧ ∀ j < p.length, Divides b d ω (i, anc p j)
  | [] => by simp [IsBorn]
  | x :: p => by
      rw [IsBorn, isBorn_iff N₀ b d ω i p, List.length_cons]
      constructor
      · rintro ⟨⟨hi, h⟩, hd⟩
        refine ⟨hi, fun j hj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [anc_cons hj.le]
          exact h j hj
        · rw [anc_cons le_rfl, anc_self]
          exact hd
      · rintro ⟨hi, h⟩
        refine ⟨⟨hi, fun j hj ↦ ?_⟩, ?_⟩
        · have := h j (by omega)
          rwa [anc_cons hj.le] at this
        · have := h p.length (by omega)
          rwa [anc_cons le_rfl, anc_self] at this

private theorem isAlive_iff (b d t : ℝ) (ω : Noise) (p : List Bool) :
    IsAlive 1 b d ω t (0, p) ↔
      (∀ j < p.length, Divides b d ω (0, anc p j)) ∧
        ∑ j ∈ Finset.range p.length, lifetime b d ω (0, anc p j) ≤ t ∧
        t < ∑ j ∈ Finset.range (p.length + 1), lifetime b d ω (0, anc p j) := by
  rw [Finset.sum_range_succ, anc_self]
  simp only [IsAlive, BornBy, isBorn_iff, birthTime_eq_sum, zero_lt_one, true_and]
  tauto

/-- The probability `q^k e^{-λt} (λt)^k / k!`, `q = b / (b + d)`, `λ = b + d`, that the potential
cell at depth `k` of the founder's line is alive at time `t`. -/
private noncomputable def pathProb (b d t : ℝ) (k : ℕ) : ℝ :=
  (b / (b + d)) ^ k * (Real.exp (-((b + d) * t)) * ((b + d) * t) ^ k / k.factorial)

private theorem pathProb_nonneg {b d t : ℝ} (hb : 0 ≤ b) (hbd : 0 < b + d) (ht : 0 ≤ t)
    (k : ℕ) : 0 ≤ pathProb b d t k := by
  have : 0 ≤ (b + d) * t := mul_nonneg hbd.le ht
  unfold pathProb
  positivity

private theorem noiseLaw_isAlive {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d)
    {t : ℝ} (ht : 0 ≤ t) (m : ℝ≥0) (p : List Bool) :
    noiseLaw m {ω | IsAlive 1 b d ω t (0, p)} = ENNReal.ofReal (pathProb b d t p.length) := by
  set k := p.length with hk
  have hq0 : 0 ≤ b / (b + d) := div_nonneg hb hbd.le
  have hq1 : b / (b + d) ≤ 1 := (div_le_one hbd).2 (by linarith)
  have hinj : Function.Injective fun j : Fin (k + 1) ↦ ((0 : ℕ), anc p j) := by
    intro j j' h
    have h' := congrArg (fun c : Cell ↦ c.2.length) h
    simp only at h'
    rw [length_anc (by omega), length_anc (by omega)] at h'
    exact Fin.ext h'
  have hρmeas : Measurable fun (ω : Noise) (j : Fin (k + 1)) ↦ ω ((0 : ℕ), anc p j) := by
    fun_prop
  have hmap : (noiseLaw m).map (fun (ω : Noise) (j : Fin (k + 1)) ↦ ω ((0 : ℕ), anc p j)) =
      Measure.pi fun _ ↦ (volume : Measure I).prod ((volume : Measure I).prod
        (poissonMeasure m)) := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Cell ↦ cellLaw m)
      (f := fun j : Fin (k + 1) ↦ ((0 : ℕ), anc p j)) hinj
  have hρ : MeasurePreserving (fun (ω : Noise) (j : Fin (k + 1)) ↦ ω ((0 : ℕ), anc p j))
      (noiseLaw m) _ := ⟨hρmeas, hmap⟩
  set ℓ : I → ℝ := fun x ↦ -Real.log (x : ℝ) / (b + d) with hℓdef
  set A : Set (Fin (k + 1) → I) :=
    {x | ∑ j : Fin k, ℓ (x j.castSucc) ≤ t ∧ t < ∑ j : Fin (k + 1), ℓ (x j)} with hA
  set D : Set (Fin (k + 1) → I × ℕ) :=
    Set.pi univ fun j ↦ if (j : ℕ) < k then {w : I × ℕ | (w.1 : ℝ) < b / (b + d)} else univ
    with hD
  set e := MeasurableEquiv.arrowProdEquivProdArrow I (I × ℕ) (Fin (k + 1))
  have hℓm : Measurable ℓ := measurable_negLog (b + d)
  have hAmeas : MeasurableSet A := by
    have h1 : Measurable fun x : Fin (k + 1) → I ↦ ∑ j : Fin k, ℓ (x j.castSucc) :=
      Finset.measurable_sum _ fun j _ ↦ hℓm.comp (measurable_pi_apply j.castSucc)
    have h2 : Measurable fun x : Fin (k + 1) → I ↦ ∑ j : Fin (k + 1), ℓ (x j) :=
      Finset.measurable_sum _ fun j _ ↦ hℓm.comp (measurable_pi_apply j)
    exact (measurableSet_le h1 measurable_const).inter (measurableSet_lt measurable_const h2)
  have hDmeas : MeasurableSet D := MeasurableSet.univ_pi fun j ↦ by
    split_ifs
    · exact measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const
    · exact MeasurableSet.univ
  have hevent : {ω | IsAlive 1 b d ω t (0, p)} =
      (fun (ω : Noise) (j : Fin (k + 1)) ↦ ω ((0 : ℕ), anc p j)) ⁻¹' (e ⁻¹' (A ×ˢ D)) := by
    ext ω
    change IsAlive 1 b d ω t (0, p) ↔
      (∑ j : Fin k, ℓ ((ω ((0 : ℕ), anc p (j.castSucc : Fin (k + 1)))).1) ≤ t ∧
        t < ∑ j : Fin (k + 1), ℓ ((ω ((0 : ℕ), anc p j)).1)) ∧
      ∀ j ∈ (univ : Set (Fin (k + 1))), (ω ((0 : ℕ), anc p j)).2 ∈
        (if (j : ℕ) < k then {w : I × ℕ | (w.1 : ℝ) < b / (b + d)} else univ)
    rw [isAlive_iff]
    have hs1 : ∑ j ∈ Finset.range k, lifetime b d ω (0, anc p j) =
        ∑ j : Fin k, ℓ ((ω ((0 : ℕ), anc p (j.castSucc : Fin (k + 1)))).1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      rfl
    have hs2 : ∑ j ∈ Finset.range (k + 1), lifetime b d ω (0, anc p j) =
        ∑ j : Fin (k + 1), ℓ ((ω ((0 : ℕ), anc p j)).1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      rfl
    rw [hs1, hs2]
    have hD' : (∀ j ∈ (univ : Set (Fin (k + 1))), (ω ((0 : ℕ), anc p j)).2 ∈
        (if (j : ℕ) < k then {w : I × ℕ | (w.1 : ℝ) < b / (b + d)} else univ)) ↔
        ∀ j < k, Divides b d ω (0, anc p j) := by
      constructor
      · intro h j hj
        have := h ⟨j, by omega⟩ (mem_univ _)
        simp only [hj, ↓reduceIte] at this
        exact this
      · intro h j _
        split_ifs with hj
        · exact h j hj
        · exact mem_univ _
    rw [hD']
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hpi := measurePreserving_arrowProdEquivProdArrow I (I × ℕ) (Fin (k + 1))
    (fun _ ↦ (volume : Measure I)) (fun _ ↦ (volume : Measure I).prod (poissonMeasure m))
  have hArr : (Measure.pi fun _ : Fin (k + 1) ↦ (volume : Measure I)) A =
      ENNReal.ofReal (Real.exp (-((b + d) * t)) * ((b + d) * t) ^ k / k.factorial) := by
    have hres : (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).map
        (fun (x : ℕ → I) (j : Fin (k + 1)) ↦ x j) =
        Measure.pi fun _ : Fin (k + 1) ↦ (volume : Measure I) := by
      rw [← Measure.infinitePi_eq_pi]
      exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ (volume : Measure I))
        (f := fun j : Fin (k + 1) ↦ (j : ℕ)) Fin.val_injective
    rw [← hres, Measure.map_apply (by fun_prop) hAmeas]
    have hpre : (fun (x : ℕ → I) (j : Fin (k + 1)) ↦ x j) ⁻¹' A =
        {x | PoissonProcess.arrivalTime (fun n (x : ℕ → I) ↦ -Real.log (x n : ℝ) / (b + d))
            k x ≤ t ∧
          t < PoissonProcess.arrivalTime (fun n (x : ℕ → I) ↦ -Real.log (x n : ℝ) / (b + d))
            (k + 1) x} := by
      ext x
      change (∑ j : Fin k, ℓ (x ((j.castSucc : Fin (k + 1)) : ℕ)) ≤ t ∧
          t < ∑ j : Fin (k + 1), ℓ (x j)) ↔
        (∑ i ∈ Finset.range k, ℓ (x i) ≤ t ∧ t < ∑ i ∈ Finset.range (k + 1), ℓ (x i))
      simp only [Fin.val_castSucc]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ ℓ (x i)) k,
        Fin.sum_univ_eq_sum_range (fun i ↦ ℓ (x i)) (k + 1)]
    rw [hpre]
    exact measure_arrival_window hbd ht k
  have hw : ((volume : Measure I).prod (poissonMeasure m)) {w : I × ℕ | (w.1 : ℝ) < b / (b + d)} =
      ENNReal.ofReal (b / (b + d)) := by
    rw [show {w : I × ℕ | (w.1 : ℝ) < b / (b + d)} =
        Iio (⟨b / (b + d), hq0, hq1⟩ : I) ×ˢ univ by
        ext w; simp only [mem_prod, mem_Iio, mem_univ, and_true]; exact Iff.rfl
      , Measure.prod_prod, measure_univ, mul_one, unitInterval.volume_Iio _]
  have hDval : (Measure.pi fun _ : Fin (k + 1) ↦ (volume : Measure I).prod (poissonMeasure m)) D
      = ENNReal.ofReal (b / (b + d)) ^ k := by
    rw [Measure.pi_pi, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceIte, Fin.val_last, lt_self_iff_false,
      measure_univ, mul_one, hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hevent, hρ.measure_preimage (e.measurable (hAmeas.prod hDmeas)).nullMeasurableSet,
    hpi.measure_preimage_equiv, Measure.prod_prod, hArr, hDval, ← ENNReal.ofReal_pow hq0,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]
  rfl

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

/-- The daughter-choice lists of length `k`. -/
private def lists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 => (lists k).image (List.cons false) ∪ (lists k).image (List.cons true)

private theorem mem_lists : ∀ {k : ℕ} {p : List Bool}, p ∈ lists k ↔ p.length = k
  | 0, p => by cases p <;> simp [lists]
  | k + 1, [] => by simp [lists]
  | k + 1, x :: p => by cases x <;> simp [lists, mem_lists]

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
  have hfiber : ∀ k, ∑' p : (List.length : List Bool → ℕ) ⁻¹' {k},
        noiseLaw m {ω | IsAlive 1 b d ω t (0, (p : List Bool))} *
        ENNReal.ofReal (1 - u) ^ (checks (p : List Bool)).card =
      ENNReal.ofReal (pathProb b d t k * (2 - u) ^ k) := by
    intro k
    have hs : (List.length ⁻¹' {k} : Set (List Bool)) = ↑(lists k) := by
      ext p
      simp [mem_lists]
    have hterm : ∀ p ∈ lists k, noiseLaw m {ω | IsAlive 1 b d ω t (0, p)} *
        ENNReal.ofReal (1 - u) ^ (checks p).card =
        ENNReal.ofReal (pathProb b d t k) * ENNReal.ofReal (1 - u) ^ (checks p).card :=
      fun p hp ↦ by rw [noiseLaw_isAlive hb hd hbd ht m p, mem_lists.1 hp]
    rw [hs, Finset.tsum_subtype' (lists k) (fun p ↦ noiseLaw m {ω | IsAlive 1 b d ω t (0, p)} *
        ENNReal.ofReal (1 - u) ^ (checks p).card), Finset.sum_congr rfl hterm,
      ← Finset.mul_sum, sum_lists, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by linarith), ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_mul (pathProb_nonneg hb hbd ht k)]
    congr 2
    ring
  have hsum : HasSum (fun k ↦ pathProb b d t k * (2 - u) ^ k)
      (Real.exp ((b - d - u * b) * t)) := by
    have hy : 0 ≤ b * t * (2 - u) := mul_nonneg (mul_nonneg hb ht) (by linarith)
    have h := (hasSum_one_poissonMeasure ⟨b * t * (2 - u), hy⟩).mul_left
      (Real.exp ((b - d - u * b) * t))
    rw [mul_one] at h
    convert h using 2 with k
    change (b / (b + d)) ^ k * (Real.exp (-((b + d) * t)) * ((b + d) * t) ^ k / k.factorial) *
        (2 - u) ^ k = Real.exp ((b - d - u * b) * t) *
          (Real.exp (-(b * t * (2 - u))) * (b * t * (2 - u)) ^ k / k.factorial)
    have hbd' : b + d ≠ 0 := hbd.ne'
    have hyq : b * t * (2 - u) = b / (b + d) * ((b + d) * t) * (2 - u) := by
      field_simp
    have hexp : Real.exp ((b - d - u * b) * t) * Real.exp (-(b * t * (2 - u))) =
        Real.exp (-((b + d) * t)) := by
      rw [← Real.exp_add]
      ring_nf
    have hpow : (b / (b + d)) ^ k * ((b + d) * t) ^ k * (2 - u) ^ k = (b * t * (2 - u)) ^ k := by
      rw [← mul_pow, ← mul_pow, ← hyq]
    rw [← hexp, ← hpow]
    ring
  rw [← tsum_fiberwise _ List.length]
  refine (tsum_congr hfiber).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (pathProb_nonneg hb hbd ht k)
    (pow_nonneg (by linarith) k)) hsum.summable, hsum.tsum_eq]

/-! ### Expected counts -/

private theorem integral_ncard_eq {Ω α : Type*} [MeasurableSpace Ω] [Countable α]
    {μ : Measure Ω} {s : Ω → Set α} (hs : ∀ a, MeasurableSet {ω | a ∈ s ω}) {v : ℝ}
    (hv : 0 ≤ v) (hsum : ∑' a, μ {ω | a ∈ s ω} = ENNReal.ofReal v) :
    ∫ ω, ((s ω).ncard : ℝ) ∂μ = v := by
  have hsm : Measurable s := measurable_set_iff.2 fun a ↦ measurableSet_setOfPred.1 (hs a)
  have henc : ∀ ω, ((s ω).encard : ℝ≥0∞) = ∑' a, {ω | a ∈ s ω}.indicator 1 ω := fun ω ↦ by
    rw [← ENNReal.tsum_set_one]
    exact tsum_subtype (s ω) fun _ ↦ (1 : ℝ≥0∞)
  have hlin : ∫⁻ ω, ((s ω).encard : ℝ≥0∞) ∂μ = ENNReal.ofReal v := by
    simp_rw [henc]
    rw [lintegral_tsum fun a ↦ (measurable_one.indicator (hs a)).aemeasurable]
    simp_rw [lintegral_indicator_one (hs _)]
    exact hsum
  have hmeas : Measurable fun ω ↦ ((s ω).encard : ℝ≥0∞) :=
    Measurable.of_discrete.comp (measurable_encard.comp hsm)
  have hfin : ∀ᵐ ω ∂μ, (s ω).Finite := by
    filter_upwards [ae_lt_top hmeas (by rw [hlin]; exact ENNReal.ofReal_ne_top)] with ω hω
    rw [← ENat.toENNReal_top, ENat.toENNReal_lt] at hω
    exact Set.encard_lt_top_iff.1 hω
  have hcongr : (fun ω ↦ ENNReal.ofReal ((s ω).ncard : ℝ)) =ᵐ[μ]
      fun ω ↦ ((s ω).encard : ℝ≥0∞) := by
    filter_upwards [hfin] with ω hω
    rw [ENNReal.ofReal_natCast, ← hω.cast_ncard_eq, ENat.toENNReal_coe]
  have hm : Measurable fun ω ↦ ((s ω).ncard : ℝ) :=
    measurable_from_nat.comp (measurable_ncard.comp hsm)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ Nat.cast_nonneg _)
    hm.aestronglyMeasurable,
    lintegral_congr_ae hcongr, hlin, ENNReal.toReal_ofReal hv]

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

/-- **Mean population size of the one-founder cell forest.** Let `0 ≤ b`, `0 ≤ d`,
`0 < b + d` and `0 ≤ t`, and let `m` be any mean of the Poisson coordinate of the cell noise.
Then the expected number of cells alive at time `t` in the birth–death cell forest started from
one founder is `E[Z(t)] = e^{(b - d) t}`.

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), main text (growth rate `b - d` of the
birth–death model) and Supplementary Appendix §1.1. -/
theorem integral_popSize {b d t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : 0 < b + d) (ht : 0 ≤ t)
    (m : ℝ≥0) :
    ∫ ω, (popSize 1 b d t ω : ℝ) ∂noiseLaw m = Real.exp ((b - d) * t) := by
  refine integral_ncard_eq (s := fun ω ↦ {c | IsAlive 1 b d ω t c})
    (fun c ↦ measurableSet_isAlive 1 b d t c) (Real.exp_pos _).le ?_
  change ∑' c : Cell, noiseLaw m {ω | IsAlive 1 b d ω t c} = _
  have hzero : ∀ i p, i ≠ 0 → noiseLaw m {ω | IsAlive 1 b d ω t (i, p)} = 0 := by
    intro i p hi
    have : {ω | IsAlive 1 b d ω t (i, p)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ hi (Nat.lt_one_iff.1 (isBorn_lt hω.1.1))
    rw [this, measure_empty]
  rw [tsum_cell (f := fun c ↦ noiseLaw m {ω | IsAlive 1 b d ω t c}) hzero]
  exact tsum_noiseLaw_isAlive hb hd hbd ht m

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
  exact integral_ncard_eq (measurableSet_sensSet b d u t) (Real.exp_pos _).le hsum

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
  exact integral_ncard_eq (measurableSet_resSet b d u t) (sub_nonneg.2 hle) hsum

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

/-- **Expected pre-existing resistant cells at detection.** Let `0 ≤ d < b`, `1 < M`,
`T = (ln M) / (b - d)`, and let `m` be any mean of the Poisson coordinate of the cell noise.
Then:

* the expected number of cells alive at time `T` is `M`;
* for every real `u`, `∫_0^T u b e^{(b - d) s} e^{(b - d) (T - s)} ds = u b M ln M / (b - d)`
  and `u b M ln M / (b - d) = u M ln M / (1 - d / b)`;
* for `0 ≤ u ≤ 1`, `E[R(T)] ≤ u M ln M / (1 - d / b)`;
* `E[R(T)] / (u M ln M / (1 - d / b))` tends to `1` as `u` decreases to `0`.

Source: L. A. Diaz Jr, R. T. Williams, J. Wu, et al., *The molecular evolution of acquired
resistance to targeted EGFR blockade in colorectal cancers*, Nature 486 (2012), 537–540,
<https://doi.org/10.1038/nature11219> (PMC3436069), main text (branching-process model of
pre-existing KRAS mutations) and Supplementary Appendix §§1.1, 2 and 4; Y. Iwasa, M. A. Nowak, F.
Michor, *Evolution of resistance during clonal expansion*, Genetics 172 (2006), 2557–2566,
<https://doi.org/10.1534/genetics.105.049791>, abstract (mean number of resistant cells at detection
size `M`). -/
theorem expected_preexisting_resistant_cells {b d M T : ℝ} (hd : 0 ≤ d) (hdb : d < b)
    (hM : 1 < M) (hT : T = Real.log M / (b - d)) (m : ℝ≥0) :
    ∫ ω, (popSize 1 b d T ω : ℝ) ∂noiseLaw m = M ∧
    (∀ u : ℝ, ∫ s in (0 : ℝ)..T, u * b * Real.exp ((b - d) * s) * Real.exp ((b - d) * (T - s)) =
        u * b * M * Real.log M / (b - d) ∧
      u * b * M * Real.log M / (b - d) = u * M * Real.log M / (1 - d / b)) ∧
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
  have hsplit : ∀ u : ℝ, u * b * M * Real.log M / (b - d) = u * M * Real.log M / (1 - d / b) := by
    intro u
    rw [one_sub_div hb.ne']
    field_simp
  have hkey : ∀ u : ℝ, u * b * T * Real.exp ((b - d) * T) = u * M * Real.log M / (1 - d / b) := by
    intro u
    rw [← hsplit, hexpT, hT]
    field_simp
  refine ⟨by rw [integral_popSize hb.le hd hbd hT0.le m, hexpT], fun u ↦ ⟨?_, hsplit u⟩,
    fun u hu0 hu1 ↦ ?_, ?_⟩
  · rw [integral_mutationInflow, hexpT, hT]
    field_simp
  · rw [← hkey]
    exact integral_resistantCount_le hb.le hd hbd hu0 hu1 hT0.le
  · exact (tendsto_integral_resistantCount_div hb hd hT0).congr fun u ↦ by rw [hkey]

end Domains.Biology.CancerGenomics.PreexistingResistance
