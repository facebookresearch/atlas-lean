/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism
public import MathlibExt.GameTheory.MechanismDesign.VirtualSurplus
public import MathlibExt.GameTheory.MechanismDesign.VirtualWelfare
public import MathlibExt.GameTheory.Mechanisms.MyersonPayment
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Myerson's optimal single-item auction: the regular case

There are `n` bidders with independent private values; bidder `i`'s value has a continuous,
strictly positive density `f i` on `[0, h i]`, `h i > 0`, of mass one, and the virtual value
`φᵢ(t) = t - (1 - Fᵢ(t)) / fᵢ(t)` (`SingleParameter.virtualValue`) is nondecreasing on
`[0, h i]` (regularity). The seller's value is `0`. This is Myerson's model with supports
`[aᵢ, bᵢ]` specialized to the lower endpoint `aᵢ = 0`: Myerson's payment integrates the
allocation curve from `0`, so the lowest type gets zero utility. Positive lower endpoints are not
covered. Values are private (Myerson's revision effects are zero), and where Myerson's §5
assumes increasing virtual values, nondecreasing ones suffice here.

A *score auction* (`scoreAlloc`, `scorePay`) gives the item to the bidder whose score
`σ i (b i)` is positive and maximal, breaking ties between equal scores by the least index (a
rule that depends on the scores only, never on the raw own report); if no score is positive
the item is withheld. The winner pays Myerson's payment
`b i * xᵢ(b) - ∫₀^{b i} xᵢ(z, b₋ᵢ) dz` (`myersonPayment`). For every score function the
allocation is feasible at every profile, and the auction is ex-post individually rational and
normalized on nonnegative reports; for nondecreasing scores it is DSIC on nonnegative values and
reports. For measurable, nondecreasing scores and the product law above, we prove measurability
of the allocation and payments, integrability of the payments jointly and at every legal fixed
own report in `[0, h i]`, Bayesian incentive compatibility and interim individual rationality,
hence membership in the benchmark class `IsFeasibleBICIR` (`isFeasibleBICIR_scoreAuction`).

The *virtual-score auction* `optimalAlloc`/`optimalPay` uses the scores
`score i z = φᵢ(clamp z)`, Myerson's virtual value of the report clamped to the support. Under
the product law above and regularity it is optimal (Myerson 1981, §§4–5; Roughgarden, CS364A
Lecture 5, §3, proves optimality among DSIC auctions): no mechanism in `IsFeasibleBICIR` earns
more expected revenue (`integral_sum_pay_le_optimal`), and the auction attains the greatest
revenue in that class (`isGreatest_optimalRevenue`). `IsFeasibleBICIR` asks for a measurable
allocation that is feasible at every profile, payments integrable jointly and at every legal
fixed own report in `[0, h i]`, Bayesian incentive compatibility on `[0, h i]` and interim
individual rationality, all under the same product law. The proof reduces both mechanisms to
expected virtual surplus with the revenue identity (4.12) `SingleParameter.integral_sum_payment_eq`
(`integral_sum_scorePay_eq`) and maximizes virtual surplus pointwise over the feasible set
(`sum_mul_le_sum_mul_scoreWinAlloc`, `integral_sum_pay_le_scorePay`).

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58--73, §4 (4.12)
  and Lemma 3, §5.
* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, Fall 2013,
  Lecture 5, §3.
-/

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction

open MeasureTheory Set Function
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

/-! ### Feasibility and the score-based winner -/

/-- **Single-item feasible allocations**: nonnegative allocation probabilities summing to at
most one, so withholding the item is feasible. -/
def feasibleSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

theorem mem_Icc_of_mem_feasibleSet {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : x ∈ feasibleSet ι) (i : ι) : x i ∈ Icc (0 : ℝ) 1 :=
  ⟨hx.1 i, (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2⟩

/-- **Score winner.** Bidder `i` wins at the score vector `s` when its score is positive and
maximal and strictly exceeds the scores of all lower-indexed bidders (least-index tie-break
among equal maximal scores). -/
def IsScoreWinner {n : ℕ} (s : Fin n → ℝ) (i : Fin n) : Prop :=
  0 < s i ∧ (∀ j, s j ≤ s i) ∧ ∀ j, j < i → s j < s i

open Classical in
/-- **Score-based allocation.** One unit to the score winner, if any; nothing otherwise. -/
noncomputable def scoreWinAlloc {n : ℕ} (s : Fin n → ℝ) (i : Fin n) : ℝ :=
  if IsScoreWinner s i then 1 else 0

theorem scoreWinAlloc_of_isScoreWinner {n : ℕ} {s : Fin n → ℝ} {i : Fin n}
    (h : IsScoreWinner s i) : scoreWinAlloc s i = 1 := by
  unfold scoreWinAlloc; exact ite_eq_left h

theorem scoreWinAlloc_of_not_isScoreWinner {n : ℕ} {s : Fin n → ℝ} {i : Fin n}
    (h : ¬ IsScoreWinner s i) : scoreWinAlloc s i = 0 := by
  unfold scoreWinAlloc; exact ite_eq_right h

theorem scoreWinAlloc_mem_Icc {n : ℕ} (s : Fin n → ℝ) (i : Fin n) :
    scoreWinAlloc s i ∈ Icc (0 : ℝ) 1 := by
  by_cases h : IsScoreWinner s i
  · rw [scoreWinAlloc_of_isScoreWinner h]; exact ⟨zero_le_one, le_rfl⟩
  · rw [scoreWinAlloc_of_not_isScoreWinner h]; exact ⟨le_rfl, zero_le_one⟩

/-- At most one bidder wins. -/
theorem IsScoreWinner.unique {n : ℕ} {s : Fin n → ℝ} {i k : Fin n} (hi : IsScoreWinner s i)
    (hk : IsScoreWinner s k) : i = k := by
  rcases lt_trichotomy i k with hik | hik | hik
  · exact absurd (hk.2.2 i hik) (not_lt.2 (hi.2.1 k))
  · exact hik
  · exact absurd (hi.2.2 k hik) (not_lt.2 (hk.2.1 i))

/-- If some score is positive, a winner exists. -/
theorem exists_isScoreWinner {n : ℕ} {s : Fin n → ℝ} (hpos : ∃ j, 0 < s j) :
    ∃ w, IsScoreWinner s w := by
  obtain ⟨j₀, hj₀⟩ := hpos
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ s ⟨j₀, Finset.mem_univ j₀⟩
  have hS : (Finset.univ.filter fun k => s k = s m).Nonempty :=
    ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ m, rfl⟩⟩
  set w := (Finset.univ.filter fun k => s k = s m).min' hS with hw
  have hwm : s w = s m := (Finset.mem_filter.1 (Finset.min'_mem _ hS)).2
  refine ⟨w, ?_, fun j => ?_, fun j hj => ?_⟩
  · rw [hwm]; exact hj₀.trans_le (hm j₀ (Finset.mem_univ _))
  · rw [hwm]; exact hm j (Finset.mem_univ _)
  · rcases (show s j ≤ s w by rw [hwm]; exact hm j (Finset.mem_univ _)).lt_or_eq with h | h
    · exact h
    · have hjS : j ∈ Finset.univ.filter fun k => s k = s m :=
        Finset.mem_filter.2 ⟨Finset.mem_univ j, h.trans hwm⟩
      exact absurd (Finset.min'_le _ j hjS) (not_le.2 hj)

/-- The score-based allocation is a feasible single-item allocation. -/
theorem scoreWinAlloc_mem_feasibleSet {n : ℕ} (s : Fin n → ℝ) :
    scoreWinAlloc s ∈ feasibleSet (Fin n) := by
  refine ⟨fun i => (scoreWinAlloc_mem_Icc s i).1, ?_⟩
  by_cases hw : ∃ w, IsScoreWinner s w
  · obtain ⟨w, hw⟩ := hw
    rw [Finset.sum_eq_single w (fun j _ hj => scoreWinAlloc_of_not_isScoreWinner
      (fun hj' => hj (hj'.unique hw))) (fun h => absurd (Finset.mem_univ w) h),
      scoreWinAlloc_of_isScoreWinner hw]
  · push Not at hw
    rw [Finset.sum_eq_zero fun j _ => scoreWinAlloc_of_not_isScoreWinner (hw j)]
    exact zero_le_one

/-- The surplus `∑ⱼ sⱼ xⱼ` of the score-based allocation is nonnegative and at least every
score `sₖ`. -/
theorem le_sum_mul_scoreWinAlloc {n : ℕ} (s : Fin n → ℝ) :
    0 ≤ ∑ j, s j * scoreWinAlloc s j ∧ ∀ k, s k ≤ ∑ j, s j * scoreWinAlloc s j := by
  by_cases hpos : ∃ j, 0 < s j
  · obtain ⟨w, hw⟩ := exists_isScoreWinner hpos
    have hsum : ∑ j, s j * scoreWinAlloc s j = s w := by
      rw [Finset.sum_eq_single w (fun j _ hj => by
          rw [scoreWinAlloc_of_not_isScoreWinner (fun hj' => hj (hj'.unique hw)), mul_zero])
        (fun h => absurd (Finset.mem_univ w) h), scoreWinAlloc_of_isScoreWinner hw, mul_one]
    rw [hsum]
    exact ⟨hw.1.le, hw.2.1⟩
  · push Not at hpos
    have hsum : ∑ j, s j * scoreWinAlloc s j = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [scoreWinAlloc_of_not_isScoreWinner (fun hj => absurd hj.1 (not_lt.2 (hpos j))),
          mul_zero]
    rw [hsum]
    exact ⟨le_rfl, hpos⟩

/-- **Pointwise virtual-surplus maximization.** Over the feasible single-item allocations,
the score-based allocation maximizes the score-weighted surplus `∑ⱼ sⱼ qⱼ`, at every score
vector, including all-negative scores (withhold) and ties. -/
theorem sum_mul_le_sum_mul_scoreWinAlloc {n : ℕ} (s q : Fin n → ℝ) (hq : q ∈ feasibleSet (Fin n)) :
    ∑ j, s j * q j ≤ ∑ j, s j * scoreWinAlloc s j := by
  obtain ⟨hM0, hMj⟩ := le_sum_mul_scoreWinAlloc s
  set M := ∑ j, s j * scoreWinAlloc s j
  calc ∑ j, s j * q j ≤ ∑ j, M * q j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hMj j) (hq.1 j)
    _ = M * ∑ j, q j := (Finset.mul_sum _ _ _).symm
    _ ≤ M := mul_le_of_le_one_right hM0 hq.2

/-- The score-based allocation maximizes the score-weighted surplus `dotProduct s` over the
feasible set, so it is a selection `opt` in the sense of
`monotone_allocation_of_monotone_virtualValue`. -/
theorem isMaxOn_scoreWinAlloc {n : ℕ} (s : Fin n → ℝ) :
    IsMaxOn (dotProduct s) (feasibleSet (Fin n)) (scoreWinAlloc s) :=
  isMaxOn_iff.2 fun q hq => sum_mul_le_sum_mul_scoreWinAlloc s q hq

/-- Raising one's own score never removes the win. -/
theorem scoreWinAlloc_update_mono {n : ℕ} (s : Fin n → ℝ) (i : Fin n) {σ τ : ℝ} (hστ : σ ≤ τ) :
    scoreWinAlloc (update s i σ) i ≤ scoreWinAlloc (update s i τ) i := by
  by_cases h : IsScoreWinner (update s i σ) i
  · have h' : IsScoreWinner (update s i τ) i := by
      obtain ⟨h1, h2, h3⟩ := h
      rw [update_self] at h1 h2 h3
      refine ⟨by rw [update_self]; linarith, fun j => ?_, fun j hj => ?_⟩
      · rw [update_self]
        by_cases hji : j = i
        · rw [hji, update_self]
        · have := h2 j
          rw [update_of_ne hji] at this ⊢
          linarith
      · rw [update_self]
        have hji : j ≠ i := ne_of_lt hj
        have := h3 j hj
        rw [update_of_ne hji] at this ⊢
        linarith
    rw [scoreWinAlloc_of_isScoreWinner h, scoreWinAlloc_of_isScoreWinner h']
  · rw [scoreWinAlloc_of_not_isScoreWinner h]
    exact (scoreWinAlloc_mem_Icc _ _).1

/-! ### Clamping and virtual scores -/

/-- Clamp a report to `[0, h]`: `max 0 (min h z)`, which lies in `[0, h]` when `0 ≤ h`
(`clampValue_mem`). -/
def clampValue (h z : ℝ) : ℝ := max 0 (min h z)

theorem clampValue_mem {h : ℝ} (hh : 0 ≤ h) (z : ℝ) : clampValue h z ∈ Icc 0 h :=
  ⟨le_max_left _ _, max_le hh (min_le_left _ _)⟩

theorem clampValue_of_mem {h z : ℝ} (hz : z ∈ Icc 0 h) : clampValue h z = z := by
  unfold clampValue; rw [min_eq_right hz.2, max_eq_right hz.1]

theorem monotone_clampValue (h : ℝ) : Monotone (clampValue h) :=
  fun _ _ hab => max_le_max le_rfl (min_le_min le_rfl hab)

theorem continuous_clampValue (h : ℝ) : Continuous (clampValue h) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- **Virtual score** of bidder `i` at report `z`: the virtual value of the clamped report. On
the support `[0, h i]` it is Myerson's virtual value `φᵢ(z)`. -/
noncomputable def score {n : ℕ} (f : Fin n → ℝ → ℝ) (h : Fin n → ℝ)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (i : Fin n) (z : ℝ) : ℝ :=
  virtualValue (f i) 0 (h i) (hf1 i) (clampValue (h i) z)

/-- For a density that is continuous and strictly positive on `[a, b]`, `a < b`, with mass one,
the virtual value is continuous on `[a, b]`. -/
private theorem continuousOn_virtualValue {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hfpos : ∀ t ∈ Icc a b, 0 < f t)
    (hf1 : ∫ t in a..b, f t = 1) :
    ContinuousOn (fun t => virtualValue f a b hf1 t) (Icc a b) := by
  have hInt : IntegrableOn f (uIcc a b) volume := by
    rw [uIcc_of_le hab.le]; exact hfc.integrableOn_Icc
  have hF : ContinuousOn (fun s => ∫ u in a..s, f u) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := f)
      (a := a) (b := b) hInt
    rw [uIcc_of_le hab.le] at h
    exact h
  have hnum : ContinuousOn (fun s => 1 - ∫ u in a..s, f u) (Icc a b) :=
    continuousOn_const.sub hF
  have hdiv : ContinuousOn ((fun s => 1 - ∫ u in a..s, f u) / f) (Icc a b) :=
    hnum.div hfc (fun s hs => ne_of_gt (hfpos s hs))
  exact continuousOn_id.sub hdiv

section Scores

variable {n : ℕ} {f : Fin n → ℝ → ℝ} {h : Fin n → ℝ}
  {hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1}

theorem score_of_mem (i : Fin n) {z : ℝ} (hz : z ∈ Icc 0 (h i)) :
    score f h hf1 i z = virtualValue (f i) 0 (h i) (hf1 i) z := by
  unfold score; rw [clampValue_of_mem hz]

theorem continuous_score (hh : ∀ i, 0 < h i) (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t) (i : Fin n) :
    Continuous (score f h hf1 i) :=
  (continuousOn_virtualValue (hh i) (hfc i) (hfpos i) (hf1 i)).comp_continuous
    (continuous_clampValue (h i)) (clampValue_mem (hh i).le)

theorem monotone_score (hh : ∀ i, 0 < h i)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) 0 (h i) (hf1 i)) (Icc 0 (h i))) (i : Fin n) :
    Monotone (score f h hf1 i) := fun _ _ hzz =>
  hreg i (clampValue_mem (hh i).le _) (clampValue_mem (hh i).le _) (monotone_clampValue _ hzz)

/-- **Bounded scores.** If bidder `i`'s value density is continuous and strictly positive on
`[0, h i]`, `h i > 0`, with mass one, its virtual score is bounded over all real reports (a
report is clamped to the support before its virtual value is taken). -/
theorem exists_abs_score_le (hh : ∀ i, 0 < h i) (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t) (i : Fin n) :
    ∃ C, ∀ z, |score f h hf1 i z| ≤ C := by
  obtain ⟨x, _, hxmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hh i).le)
    (continuousOn_virtualValue (hh i) (hfc i) (hfpos i) (hf1 i)).norm
  exact ⟨‖virtualValue (f i) 0 (h i) (hf1 i) x‖, fun z => hxmax (clampValue_mem (hh i).le z)⟩

end Scores

/-! ### Score auctions: score winner with Myerson payments

A *score auction* is given by one score function `σ j` per bidder. It allocates the item to the
score winner of the score profile `j ↦ σ j (t j)` and charges Myerson's payment. With
measurable nondecreasing scores it is feasible, DSIC, ex-post IR, normalized and, under the
product law, admissible. The virtual-score auction (`optimalAlloc`) is an instance. -/

section ScoreAuction

variable {n : ℕ} {σ : Fin n → ℝ → ℝ}

variable (σ) in
/-- **Allocation of the score auction**: the score winner of the profile `j ↦ σ j (t j)`. -/
noncomputable def scoreAlloc (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  scoreWinAlloc (fun j => σ j (t j)) i

variable (σ) in
/-- **Payment of the score auction**: Myerson's payment
`t i * xᵢ(t) - ∫₀^{t i} xᵢ(z, t₋ᵢ) dz` for the own-report allocation curve. -/
noncomputable def scorePay (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  myersonPayment (fun z => scoreAlloc σ (update t i z) i) (t i)

theorem scoreAlloc_mem_feasibleSet (t : Fin n → ℝ) : scoreAlloc σ t ∈ feasibleSet (Fin n) :=
  scoreWinAlloc_mem_feasibleSet _

theorem scoreAlloc_mem_Icc (t : Fin n → ℝ) (i : Fin n) : scoreAlloc σ t i ∈ Icc (0 : ℝ) 1 :=
  scoreWinAlloc_mem_Icc _ _

/-- **Score-only tie policy**: the allocation depends on the reports only through their
scores, so profiles with equal scores (as on a flat virtual interval) get the same
allocation, whatever the raw reports. -/
theorem scoreAlloc_congr {t t' : Fin n → ℝ} (h : ∀ j, σ j (t j) = σ j (t' j)) :
    scoreAlloc σ t = scoreAlloc σ t' := by
  funext i
  unfold scoreAlloc
  rw [show (fun j => σ j (t j)) = fun j => σ j (t' j) from funext h]

/-- **Monotone own-report allocation** for nondecreasing scores, over all real reports. -/
theorem monotone_scoreAlloc_update (hσm : ∀ j, Monotone (σ j)) (t : Fin n → ℝ) (i : Fin n) :
    Monotone fun z => scoreAlloc σ (update t i z) i := by
  intro z z' hzz
  simp only [scoreAlloc]
  rw [funext (Function.apply_update σ t i z), funext (Function.apply_update σ t i z')]
  exact scoreWinAlloc_update_mono _ i (hσm i hzz)

theorem measurable_scoreAlloc (hσ : ∀ j, Measurable (σ j)) (i : Fin n) :
    Measurable fun t => scoreAlloc σ t i := by
  have hm : ∀ j, Measurable fun t : Fin n → ℝ => σ j (t j) := fun j =>
    (hσ j).comp (measurable_pi_apply j)
  have hset : {t : Fin n → ℝ | IsScoreWinner (fun j => σ j (t j)) i} =
      {t | 0 < σ i (t i)} ∩
        ((⋂ j, {t | σ j (t j) ≤ σ i (t i)}) ∩ ⋂ j, {t | j < i → σ j (t j) < σ i (t i)}) := by
    ext t; simp [IsScoreWinner]
  have hS : MeasurableSet {t : Fin n → ℝ | IsScoreWinner (fun j => σ j (t j)) i} := by
    rw [hset]
    refine (measurableSet_lt measurable_const (hm i)).inter
      ((MeasurableSet.iInter fun j => measurableSet_le (hm j) (hm i)).inter
        (MeasurableSet.iInter fun j => ?_))
    by_cases hji : j < i
    · simpa [hji] using measurableSet_lt (hm j) (hm i)
    · simp [hji]
  exact Measurable.ite hS measurable_const measurable_const

/-- The payment at an updated profile depends only on the own-report allocation curve. -/
theorem scorePay_update (t : Fin n → ℝ) (i : Fin n) (z : ℝ) :
    scorePay σ (update t i z) i = myersonPayment (fun y => scoreAlloc σ (update t i y) i) z := by
  unfold scorePay
  simp only [update_idem, update_self]

/-- **Normalization**: a report of `0` pays `0`. -/
theorem scorePay_update_zero (t : Fin n → ℝ) (i : Fin n) : scorePay σ (update t i 0) i = 0 := by
  rw [scorePay_update]
  exact myerson_payment_zero

/-- The truthful ex-post utility is the integral of the own-report allocation curve. -/
theorem score_utility_eq (t : Fin n → ℝ) (i : Fin n) (v : ℝ) :
    v * scoreAlloc σ (update t i v) i - scorePay σ (update t i v) i =
      ∫ y in (0 : ℝ)..v, scoreAlloc σ (update t i y) i := by
  rw [scorePay_update]
  unfold myersonPayment
  ring

/-- **Ex-post individual rationality** of truthful reports `v ≥ 0`. -/
theorem score_utility_nonneg (t : Fin n → ℝ) (i : Fin n) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ v * scoreAlloc σ (update t i v) i - scorePay σ (update t i v) i := by
  rw [score_utility_eq]
  exact intervalIntegral.integral_nonneg hv fun y _ => (scoreAlloc_mem_Icc _ _).1

/-- **Ex-post dominant-strategy incentive compatibility** for nondecreasing scores: with the
other reports fixed, a bidder of nonnegative value `v` gains nothing by reporting any other
nonnegative bid `b'`. -/
theorem score_dsic (hσm : ∀ j, Monotone (σ j)) (t : Fin n → ℝ) (i : Fin n) {v b' : ℝ}
    (hv : 0 ≤ v) (hb' : 0 ≤ b') :
    v * scoreAlloc σ (update t i b') i - scorePay σ (update t i b') i ≤
      v * scoreAlloc σ (update t i v) i - scorePay σ (update t i v) i := by
  rw [scorePay_update, scorePay_update]
  exact myerson_payment_dsic ((monotone_scoreAlloc_update hσm t i).monotoneOn _) v hv b' hb'

variable (σ) in
/-- **The score auction** as a single-item quasilinear mechanism. -/
noncomputable def scoreMechanism : QuasilinearMechanism (Fin n) (feasibleSet (Fin n)) where
  alloc := scoreAlloc σ
  pay := scorePay σ
  alloc_mem b _ := scoreAlloc_mem_feasibleSet b

theorem scoreMechanism_isDSIC (hσm : ∀ j, Monotone (σ j)) : (scoreMechanism σ).IsDSIC :=
  fun i _ _ b hv hb' _ => score_dsic hσm b i hv hb'

theorem scoreMechanism_isIndividuallyRational : (scoreMechanism σ).IsIndividuallyRational :=
  fun i _ b hv _ => score_utility_nonneg b i hv

theorem scoreMechanism_isNormalized : (scoreMechanism σ).IsNormalized :=
  fun i b _ => scorePay_update_zero b i

/-- For jointly measurable `F` and measurable endpoints `lo, hi`, the integral of `F (x, z)`
over `(lo x, hi x]` is measurable in `x`. -/
theorem measurable_setIntegral_Ioc {α : Type*} [MeasurableSpace α] {F : α × ℝ → ℝ}
    (hF : Measurable F) {lo hi : α → ℝ} (hlo : Measurable lo) (hhi : Measurable hi) :
    Measurable fun x => ∫ z in Ioc (lo x) (hi x), F (x, z) := by
  have hS : MeasurableSet {q : α × ℝ | q.2 ∈ Ioc (lo q.1) (hi q.1)} :=
    (measurableSet_lt (hlo.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hhi.comp measurable_fst))
  have hG : StronglyMeasurable
      fun q : α × ℝ => (Ioc (lo q.1) (hi q.1)).indicator (fun z => F (q.1, z)) q.2 := by
    have e : (fun q : α × ℝ => (Ioc (lo q.1) (hi q.1)).indicator (fun z => F (q.1, z)) q.2) =
        fun q => if q.2 ∈ Ioc (lo q.1) (hi q.1) then F q else 0 := by
      funext q
      simp only [indicator_apply, Prod.mk.eta]
    rw [e]
    exact (Measurable.ite hS hF measurable_const).stronglyMeasurable
  have e2 : (fun x => ∫ z in Ioc (lo x) (hi x), F (x, z)) =
      fun x => ∫ z, (Ioc (lo x) (hi x)).indicator (fun z => F (x, z)) z :=
    funext fun x => (integral_indicator measurableSet_Ioc).symm
  rw [e2]
  exact (hG.integral_prod_right' (ν := volume)).measurable

theorem measurable_scorePay (hσ : ∀ j, Measurable (σ j)) (i : Fin n) :
    Measurable fun t => scorePay σ t i := by
  have hG : Measurable fun q : (Fin n → ℝ) × ℝ => scoreAlloc σ (update q.1 i q.2) i :=
    (measurable_scoreAlloc hσ i).comp measurable_update'
  have h1 := measurable_setIntegral_Ioc hG (lo := fun _ => (0 : ℝ)) (hi := fun t => t i)
    measurable_const (measurable_pi_apply i)
  have h2 := measurable_setIntegral_Ioc hG (lo := fun t => t i) (hi := fun _ => (0 : ℝ))
    (measurable_pi_apply i) measurable_const
  have hA : Measurable fun t : Fin n → ℝ => scoreAlloc σ (update t i (t i)) i :=
    hG.comp (measurable_id.prodMk (measurable_pi_apply i))
  exact ((measurable_pi_apply i).mul hA).sub (h1.sub h2)

theorem abs_scorePay_le (t : Fin n → ℝ) (i : Fin n) : |scorePay σ t i| ≤ 2 * |t i| := by
  unfold scorePay myersonPayment
  have hx := scoreAlloc_mem_Icc (σ := σ) (update t i (t i)) i
  have h1 : |t i * scoreAlloc σ (update t i (t i)) i| ≤ |t i| := by
    rw [abs_mul]
    have : |scoreAlloc σ (update t i (t i)) i| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
    calc |t i| * |scoreAlloc σ (update t i (t i)) i| ≤ |t i| * 1 :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |t i| := mul_one _
  have h2 : |∫ z in (0 : ℝ)..t i, scoreAlloc σ (update t i z) i| ≤ |t i| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t i) (C := 1)
      (f := fun z => scoreAlloc σ (update t i z) i) (fun z _ => by
        have hz := scoreAlloc_mem_Icc (σ := σ) (update t i z) i
        rw [Real.norm_eq_abs]
        exact abs_le.2 ⟨by linarith [hz.1], hz.2⟩)
    rw [Real.norm_eq_abs, one_mul, sub_zero] at this
    exact this
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Type zero gets zero interim utility, for any measure `μ` on profiles (a report of `0` pays
`0`). -/
theorem score_truthfulUtility_zero (μ : Measure (Fin n → ℝ)) (i : Fin n) :
    truthfulUtility (interimAlloc μ (scoreAlloc σ) i) (interimPayment μ (scorePay σ) i) 0 = 0 := by
  unfold truthfulUtility interimPayment
  simp only [scorePay_update_zero, integral_zero, zero_mul, sub_zero]

end ScoreAuction

/-! ### The product law, admissibility and the benchmark class -/

section Law

variable {n : ℕ} {f : Fin n → ℝ → ℝ} {h : Fin n → ℝ}

variable (f h) in
/- The bidders' value laws are probability measures (`isProbabilityMeasure_valueLaw` at each
bidder). -/
private theorem isProbabilityMeasure_valueLaw_zero (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (j : Fin n) :
    IsProbabilityMeasure (valueLaw f (fun _ => 0) h j) :=
  isProbabilityMeasure_valueLaw (hh j) (hfc j) (hfpos j) (hf1 j)

/-- Under the product of value laws with continuous, strictly positive densities of mass one
on `[0, h i]`, `h i > 0`, the `i`-th coordinate lies in `[0, h i]` almost surely. -/
theorem ae_mem_Icc (hh : ∀ i, 0 < h i) (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (i : Fin n) :
    ∀ᵐ t ∂(Measure.pi (valueLaw f (fun _ => 0) h)), t i ∈ Icc 0 (h i) := by
  have := isProbabilityMeasure_valueLaw_zero f h hh hfc hfpos hf1
  have hsupp : ∀ᵐ s ∂(valueLaw f (fun _ => 0) h i), s ∈ Icc 0 (h i) := by
    apply ae_iff.mpr
    change (valueLaw f (fun _ => 0) h i) (Icc 0 (h i))ᶜ = 0
    have h0 : (volume.restrict (Icc (0 : ℝ) (h i))) (Icc 0 (h i))ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
    exact withDensity_absolutelyContinuous (volume.restrict (Icc (0 : ℝ) (h i)))
      (fun t => ENNReal.ofReal (f i t)) h0
  have hmp := measurePreserving_eval (valueLaw f (fun _ => 0) h) i
  rw [← hmp.map_eq] at hsupp
  have hmeas : MeasurableSet {x : ℝ | x ∈ Icc 0 (h i)} :=
    (measurableSet_Icc : MeasurableSet (Icc 0 (h i)))
  exact (ae_map_iff hmp.measurable.aemeasurable hmeas).mp hsupp

variable {σ : Fin n → ℝ → ℝ}

/-- **Integrable payments.** For measurable scores, the payments of the score auction are
integrable under the product of value laws with continuous, strictly positive densities of mass
one on `[0, h i]`, `h i > 0`. -/
theorem integrable_scorePay (hσ : ∀ j, Measurable (σ j)) (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (i : Fin n) :
    Integrable (fun t => scorePay σ t i) (Measure.pi (valueLaw f (fun _ => 0) h)) := by
  have := isProbabilityMeasure_valueLaw_zero f h hh hfc hfpos hf1
  refine Integrable.of_bound (measurable_scorePay hσ i).aestronglyMeasurable (2 * h i) ?_
  filter_upwards [ae_mem_Icc hh hfc hfpos hf1 i] with t ht
  rw [Real.norm_eq_abs]
  have h1 := abs_scorePay_le (σ := σ) t i
  have h2 : |t i| ≤ h i := abs_le.2 ⟨by linarith [ht.1, (hh i).le], ht.2⟩
  linarith

/-- **Integrable payments in every own-report slice.** For measurable scores and every fixed
real own report `s`, the payment of bidder `i` is integrable in the other reports under the
product of value laws with continuous, strictly positive densities of mass one on `[0, h i]`,
`h i > 0`. -/
theorem integrable_scorePay_update (hσ : ∀ j, Measurable (σ j)) (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (i : Fin n) (s : ℝ) :
    Integrable (fun t => scorePay σ (update t i s) i) (Measure.pi (valueLaw f (fun _ => 0) h)) := by
  have := isProbabilityMeasure_valueLaw_zero f h hh hfc hfpos hf1
  refine Integrable.of_bound
    ((measurable_scorePay hσ i).comp
      (measurable_update_left (X := fun _ : Fin n => ℝ) (a := i) (x := s))).aestronglyMeasurable
    (2 * |s|) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs]
  have := abs_scorePay_le (σ := σ) (update t i s) i
  rwa [update_self] at this

/-- For measurable scores and every fixed real own report `s`, the allocation of bidder `i`
is integrable in the other reports under the product of value laws with continuous, strictly
positive densities of mass one on `[0, h i]`, `h i > 0`. -/
theorem integrable_scoreAlloc_update (hσ : ∀ j, Measurable (σ j)) (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (i : Fin n) (s : ℝ) :
    Integrable (fun t => scoreAlloc σ (update t i s) i)
      (Measure.pi (valueLaw f (fun _ => 0) h)) := by
  have := isProbabilityMeasure_valueLaw_zero f h hh hfc hfpos hf1
  refine Integrable.of_bound
    ((measurable_scoreAlloc hσ i).comp
      (measurable_update_left (X := fun _ : Fin n => ℝ) (a := i) (x := s))).aestronglyMeasurable 1
    (ae_of_all _ fun t => ?_)
  have hz := scoreAlloc_mem_Icc (σ := σ) (update t i s) i
  rw [Real.norm_eq_abs]
  exact abs_le.2 ⟨by linarith [hz.1], hz.2⟩

/-- **Bayesian incentive compatibility** of a score auction with measurable, nondecreasing
scores, on `[0, h i]`, under the product of value laws with continuous, strictly positive
densities of mass one on `[0, h i]`, `h i > 0`. -/
theorem score_bic (hσ : ∀ j, Measurable (σ j)) (hσm : ∀ j, Monotone (σ j))
    (hh : ∀ i, 0 < h i) (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (i : Fin n) :
    IsIncentiveCompatibleOn
      (interimAlloc (Measure.pi (valueLaw f (fun _ => 0) h)) (scoreAlloc σ) i)
      (interimPayment (Measure.pi (valueLaw f (fun _ => 0) h)) (scorePay σ) i) 0 (h i) := by
  intro s hs t ht
  unfold truthfulUtility interimAlloc interimPayment
  have hA := integrable_scoreAlloc_update hσ hh hfc hfpos hf1 i
  have hP := integrable_scorePay_update hσ hh hfc hfpos hf1 i
  have key : ∫ τ, (t * scoreAlloc σ (update τ i s) i - scorePay σ (update τ i s) i)
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) ≤
      ∫ τ, (t * scoreAlloc σ (update τ i t) i - scorePay σ (update τ i t) i)
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) :=
    integral_mono (((hA s).const_mul t).sub (hP s)) (((hA t).const_mul t).sub (hP t))
      fun τ => score_dsic hσm τ i ht.1 hs.1
  rw [integral_sub ((hA s).const_mul t) (hP s), integral_sub ((hA t).const_mul t) (hP t),
    integral_const_mul, integral_const_mul] at key
  exact key

/-- **Interim individual rationality** of a score auction with measurable scores: every
nonnegative truthful type gets nonnegative interim utility under the product of value laws with
continuous, strictly positive densities of mass one on `[0, h i]`, `h i > 0`. -/
theorem score_interimIR (hσ : ∀ j, Measurable (σ j)) (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) (i : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ truthfulUtility
      (interimAlloc (Measure.pi (valueLaw f (fun _ => 0) h)) (scoreAlloc σ) i)
      (interimPayment (Measure.pi (valueLaw f (fun _ => 0) h)) (scorePay σ) i) s := by
  unfold truthfulUtility interimAlloc interimPayment
  have hA := integrable_scoreAlloc_update hσ hh hfc hfpos hf1 i s
  have hP := integrable_scorePay_update hσ hh hfc hfpos hf1 i s
  have key : 0 ≤ ∫ τ, (s * scoreAlloc σ (update τ i s) i - scorePay σ (update τ i s) i)
      ∂(Measure.pi (valueLaw f (fun _ => 0) h)) :=
    integral_nonneg fun τ => score_utility_nonneg τ i hs
  rw [integral_sub (hA.const_mul s) hP, integral_const_mul] at key
  exact key

variable (f h) in
/-- **Feasible Bayesian incentive-compatible, interim individually rational mechanisms with
integrable payments** under the product of the bidders' value laws on `[0, h i]`: a
measurable allocation rule `p`, feasible for a single item at every profile; a payment rule
`x`, integrable jointly and in every legal own-report slice; Bayesian incentive compatibility
of the interim rules on `[0, h i]` against truthful opponents; and nonnegative interim
utility for every type in `[0, h i]`. The predicate constrains only the mechanism `(p, x)`;
the density assumptions on `f` and `h` are separate hypotheses of the theorems that use it. -/
structure IsFeasibleBICIR (p x : (Fin n → ℝ) → Fin n → ℝ) : Prop where
  measurable_alloc : ∀ i, Measurable fun t => p t i
  alloc_mem : ∀ t, p t ∈ feasibleSet (Fin n)
  integrable_pay : ∀ i, Integrable (fun t => x t i) (Measure.pi (valueLaw f (fun _ => 0) h))
  integrable_pay_update : ∀ i, ∀ s ∈ Icc 0 (h i),
    Integrable (fun t => x (update t i s) i) (Measure.pi (valueLaw f (fun _ => 0) h))
  bic : ∀ i, IsIncentiveCompatibleOn
    (interimAlloc (Measure.pi (valueLaw f (fun _ => 0) h)) p i)
    (interimPayment (Measure.pi (valueLaw f (fun _ => 0) h)) x i) 0 (h i)
  interimIR : ∀ i, ∀ s ∈ Icc 0 (h i), 0 ≤ truthfulUtility
    (interimAlloc (Measure.pi (valueLaw f (fun _ => 0) h)) p i)
    (interimPayment (Measure.pi (valueLaw f (fun _ => 0) h)) x i) s

/-- **Admissibility of score auctions.** Under independent values with continuous, strictly
positive densities of mass one on `[0, h i]`, `h i > 0`, every score auction with measurable,
nondecreasing scores belongs to the benchmark class `IsFeasibleBICIR`. -/
theorem isFeasibleBICIR_scoreAuction (hσ : ∀ j, Measurable (σ j))
    (hσm : ∀ j, Monotone (σ j)) (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) :
    IsFeasibleBICIR f h (scoreAlloc σ) (scorePay σ) where
  measurable_alloc := measurable_scoreAlloc hσ
  alloc_mem := scoreAlloc_mem_feasibleSet
  integrable_pay := integrable_scorePay hσ hh hfc hfpos hf1
  integrable_pay_update i s _ := integrable_scorePay_update hσ hh hfc hfpos hf1 i s
  bic := score_bic hσ hσm hh hfc hfpos hf1
  interimIR i _ hs := score_interimIR hσ hh hfc hfpos hf1 i hs.1

/-- Under the product of value laws with continuous, strictly positive densities of mass one
on `[0, h i]`, `h i > 0`, the virtual surplus of a measurable allocation rule with values in
`[0, 1]` is integrable. -/
theorem integrable_sum_virtualValue_mul (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) {q : (Fin n → ℝ) → Fin n → ℝ}
    (hqm : ∀ i, Measurable fun t => q t i) (hq : ∀ t i, q t i ∈ Icc (0 : ℝ) 1) :
    Integrable (fun t => ∑ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) * q t i)
      (Measure.pi (valueLaw f (fun _ => 0) h)) := by
  have := isProbabilityMeasure_valueLaw_zero f h hh hfc hfpos hf1
  refine integrable_finsetSum _ fun i _ => ?_
  obtain ⟨C, hC⟩ := exists_abs_score_le (hf1 := hf1) hh hfc hfpos i
  have hint : Integrable (fun t => score f h hf1 i (t i) * q t i)
      (Measure.pi (valueLaw f (fun _ => 0) h)) := by
    refine Integrable.of_bound
      (((continuous_score hh hfc hfpos i).measurable.comp
        (measurable_pi_apply i)).mul (hqm i)).aestronglyMeasurable C (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hC (t i)
    have h2 := hq t i
    have h3 : |q t i| ≤ 1 := abs_le.2 ⟨by linarith [h2.1], h2.2⟩
    calc |score f h hf1 i (t i)| * |q t i| ≤ C * 1 :=
          mul_le_mul h1 h3 (abs_nonneg _) ((abs_nonneg _).trans h1)
      _ = C := mul_one C
  refine hint.congr ?_
  filter_upwards [ae_mem_Icc hh hfc hfpos hf1 i] with t ht
  rw [score_of_mem i ht]

/-- **Revenue of a score auction.** For measurable, nondecreasing scores and independent
values with continuous, strictly positive densities of mass one on `[0, h i]`, `h i > 0`, the
expected revenue equals the expected virtual surplus (Myerson's identity (4.12) with zero
lowest-type utility). -/
theorem integral_sum_scorePay_eq (hσ : ∀ j, Measurable (σ j)) (hσm : ∀ j, Monotone (σ j))
    (hh : ∀ i, 0 < h i) (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1) :
    ∫ t, ∑ i, scorePay σ t i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) =
      ∫ t, ∑ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) * scoreAlloc σ t i
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := by
  rw [integral_sum_payment_eq f (fun _ => 0) h hh hfc hfpos hf1 (measurable_scoreAlloc hσ)
    (fun t i => scoreAlloc_mem_Icc t i) (integrable_scorePay hσ hh hfc hfpos hf1)
    (fun i s _ => integrable_scorePay_update hσ hh hfc hfpos hf1 i s)
    (score_bic hσ hσm hh hfc hfpos hf1)]
  rw [Finset.sum_eq_zero fun i _ => score_truthfulUtility_zero _ i, sub_zero]

/-- **Optimality criterion.** Under independent values with continuous, strictly positive
densities of mass one on `[0, h i]`, `h i > 0`: if a score auction with measurable,
nondecreasing scores maximizes virtual surplus over the feasible set at almost every profile,
then no mechanism in the benchmark class `IsFeasibleBICIR` earns more expected revenue. -/
theorem integral_sum_pay_le_scorePay (hσ : ∀ j, Measurable (σ j))
    (hσm : ∀ j, Monotone (σ j)) (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1)
    (hmax : ∀ᵐ t ∂(Measure.pi (valueLaw f (fun _ => 0) h)), ∀ q ∈ feasibleSet (Fin n),
      ∑ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) * q i ≤
        ∑ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) * scoreAlloc σ t i)
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hadm : IsFeasibleBICIR f h p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) ≤
      ∫ t, ∑ i, scorePay σ t i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := by
  have hp01 : ∀ t i, p t i ∈ Icc (0 : ℝ) 1 :=
    fun t i => mem_Icc_of_mem_feasibleSet (hadm.alloc_mem t) i
  rw [integral_sum_payment_eq f (fun _ => 0) h hh hfc hfpos hf1 hadm.measurable_alloc hp01
    hadm.integrable_pay hadm.integrable_pay_update hadm.bic,
    integral_sum_scorePay_eq hσ hσm hh hfc hfpos hf1]
  have hU : 0 ≤ ∑ i, truthfulUtility
      (interimAlloc (Measure.pi (valueLaw f (fun _ => 0) h)) p i)
      (interimPayment (Measure.pi (valueLaw f (fun _ => 0) h)) x i) 0 :=
    Finset.sum_nonneg fun i _ => hadm.interimIR i 0 ⟨le_rfl, (hh i).le⟩
  have hvw : ∫ t, ∑ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) * p t i
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) ≤
      ∫ t, ∑ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) * scoreAlloc σ t i
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) := by
    refine integral_mono_ae
      (integrable_sum_virtualValue_mul hh hfc hfpos hf1 hadm.measurable_alloc hp01)
      (integrable_sum_virtualValue_mul hh hfc hfpos hf1 (measurable_scoreAlloc hσ)
        (fun t i => scoreAlloc_mem_Icc t i)) ?_
    filter_upwards [hmax] with t ht
    exact ht (p t) (hadm.alloc_mem t)
  linarith

end Law

/-! ### The virtual-score auction: Myerson's optimal auction -/

section Optimal

variable {n : ℕ} {f : Fin n → ℝ → ℝ} {h : Fin n → ℝ}
  {hf1 : ∀ i, ∫ t in (0 : ℝ)..h i, f i t = 1}

variable (f h hf1) in
/-- **Allocation of the virtual-score auction**: the score winner at the profile of virtual
scores of the reports (positive, maximal score; least index among equal scores; no sale when
no score is positive). -/
noncomputable def optimalAlloc (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  scoreAlloc (score f h hf1) t i

variable (f h hf1) in
/-- **Payment of the virtual-score auction**: Myerson's payment
`t i * xᵢ(t) - ∫₀^{t i} xᵢ(z, t₋ᵢ) dz` for the own-report allocation curve. -/
noncomputable def optimalPay (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  scorePay (score f h hf1) t i

variable (f h hf1) in
/-- **The virtual-score auction** as a single-item quasilinear mechanism. -/
noncomputable def optimalMechanism : QuasilinearMechanism (Fin n) (feasibleSet (Fin n)) :=
  scoreMechanism (score f h hf1)

theorem optimalAlloc_mem_feasibleSet (t : Fin n → ℝ) :
    optimalAlloc f h hf1 t ∈ feasibleSet (Fin n) :=
  scoreAlloc_mem_feasibleSet t

theorem optimalAlloc_mem_Icc (t : Fin n → ℝ) (i : Fin n) :
    optimalAlloc f h hf1 t i ∈ Icc (0 : ℝ) 1 :=
  scoreAlloc_mem_Icc t i

/-- **Monotone own-report allocation** of the virtual-score auction, derived from
`monotone_allocation_of_monotone_virtualValue`: the score winner selects a virtual-surplus
maximizer on the whole score vector, and the own score is nondecreasing under regularity. -/
theorem monotone_optimalAlloc_update (hh : ∀ i, 0 < h i)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) 0 (h i) (hf1 i)) (Icc 0 (h i)))
    (t : Fin n → ℝ) (i : Fin n) :
    Monotone fun z => optimalAlloc f h hf1 (update t i z) i := by
  have hm := monotone_allocation_of_monotone_virtualValue (X := feasibleSet (Fin n))
    (fun j => score f h hf1 j (t j)) i (monotone_score hh hreg i)
    (fun s => ⟨scoreWinAlloc s, scoreWinAlloc_mem_feasibleSet s⟩)
    (fun _ => isMaxOn_scoreWinAlloc _)
  intro z z' hzz
  simp only [optimalAlloc, scoreAlloc]
  rw [funext (Function.apply_update (score f h hf1) t i z),
    funext (Function.apply_update (score f h hf1) t i z')]
  exact hm hzz

theorem measurable_optimalAlloc (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t) (i : Fin n) :
    Measurable fun t => optimalAlloc f h hf1 t i :=
  measurable_scoreAlloc (fun j => (continuous_score hh hfc hfpos j).measurable) i

theorem measurable_optimalPay (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t) (i : Fin n) :
    Measurable fun t => optimalPay f h hf1 t i :=
  measurable_scorePay (fun j => (continuous_score hh hfc hfpos j).measurable) i

theorem optimalPay_update_zero (t : Fin n → ℝ) (i : Fin n) :
    optimalPay f h hf1 (update t i 0) i = 0 :=
  scorePay_update_zero t i

theorem optimalMechanism_isDSIC (hh : ∀ i, 0 < h i)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) 0 (h i) (hf1 i)) (Icc 0 (h i))) :
    (optimalMechanism f h hf1).IsDSIC :=
  scoreMechanism_isDSIC (monotone_score hh hreg)

theorem optimalMechanism_isIndividuallyRational :
    (optimalMechanism f h hf1).IsIndividuallyRational :=
  scoreMechanism_isIndividuallyRational

theorem optimalMechanism_isNormalized : (optimalMechanism f h hf1).IsNormalized :=
  scoreMechanism_isNormalized

/-- **Integrable payments of the virtual-score auction** under the product of value laws with
continuous, strictly positive densities of mass one on `[0, h i]`, `h i > 0`. -/
theorem integrable_optimalPay (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t) (i : Fin n) :
    Integrable (fun t => optimalPay f h hf1 t i) (Measure.pi (valueLaw f (fun _ => 0) h)) :=
  integrable_scorePay (fun j => (continuous_score hh hfc hfpos j).measurable) hh hfc hfpos hf1 i

/-- **Integrable payments of the virtual-score auction in every own-report slice**: for every
fixed real own report, under the product of value laws with continuous, strictly positive
densities of mass one on `[0, h i]`, `h i > 0`. -/
theorem integrable_optimalPay_update (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t) (i : Fin n) (s : ℝ) :
    Integrable (fun t => optimalPay f h hf1 (update t i s) i)
      (Measure.pi (valueLaw f (fun _ => 0) h)) :=
  integrable_scorePay_update (fun j => (continuous_score hh hfc hfpos j).measurable)
    hh hfc hfpos hf1 i s

/-- **Bayesian incentive compatibility** of the virtual-score auction on `[0, h i]`, under
independent values with continuous, strictly positive densities of mass one on `[0, h i]`,
`h i > 0`, and nondecreasing virtual values on the supports (regularity). -/
theorem optimal_bic (hh : ∀ i, 0 < h i) (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) 0 (h i) (hf1 i)) (Icc 0 (h i))) (i : Fin n) :
    IsIncentiveCompatibleOn
      (interimAlloc (Measure.pi (valueLaw f (fun _ => 0) h)) (optimalAlloc f h hf1) i)
      (interimPayment (Measure.pi (valueLaw f (fun _ => 0) h)) (optimalPay f h hf1) i)
      0 (h i) :=
  score_bic (fun j => (continuous_score hh hfc hfpos j).measurable) (monotone_score hh hreg)
    hh hfc hfpos hf1 i

/-- **Admissibility.** Under independent values with continuous, strictly positive densities
of mass one on `[0, h i]`, `h i > 0`, and nondecreasing virtual values on the supports
(regularity), the virtual-score auction belongs to the benchmark class `IsFeasibleBICIR`. -/
theorem isFeasibleBICIR_optimal (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) 0 (h i) (hf1 i)) (Icc 0 (h i))) :
    IsFeasibleBICIR f h (optimalAlloc f h hf1) (optimalPay f h hf1) :=
  isFeasibleBICIR_scoreAuction (fun j => (continuous_score hh hfc hfpos j).measurable)
    (monotone_score hh hreg) hh hfc hfpos hf1

/-- **Revenue of the virtual-score auction.** Under independent values with continuous,
strictly positive densities of mass one on `[0, h i]`, `h i > 0`, and nondecreasing virtual
values on the supports (regularity), the expected revenue equals the expected virtual
surplus. -/
theorem integral_sum_optimalPay_eq (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) 0 (h i) (hf1 i)) (Icc 0 (h i))) :
    ∫ t, ∑ i, optimalPay f h hf1 t i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) =
      ∫ t, ∑ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) * optimalAlloc f h hf1 t i
        ∂(Measure.pi (valueLaw f (fun _ => 0) h)) :=
  integral_sum_scorePay_eq (fun j => (continuous_score hh hfc hfpos j).measurable)
    (monotone_score hh hreg) hh hfc hfpos hf1

/-- **Pointwise virtual-surplus maximization.** At every profile `t` with `t i ∈ [0, h i]` for
every bidder, the virtual-score auction maximizes the virtual surplus
`∑ i, φᵢ(t i) * q i` over the feasible allocations `q`. -/
theorem sum_mul_le_sum_mul_optimalAlloc {t : Fin n → ℝ} (ht : ∀ i, t i ∈ Icc 0 (h i))
    {q : Fin n → ℝ} (hq : q ∈ feasibleSet (Fin n)) :
    ∑ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) * q i ≤
      ∑ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) * optimalAlloc f h hf1 t i := by
  have e : ∀ q : Fin n → ℝ, ∑ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) * q i =
      ∑ i, score f h hf1 i (t i) * q i :=
    fun q => Finset.sum_congr rfl fun i _ => by rw [score_of_mem i (ht i)]
  rw [e q, e (optimalAlloc f h hf1 t)]
  exact sum_mul_le_sum_mul_scoreWinAlloc _ _ hq

/-- At almost every profile under the product of value laws with continuous, strictly positive
densities of mass one on `[0, h i]`, `h i > 0`, the virtual-score auction maximizes virtual
surplus over the feasible set (`sum_mul_le_sum_mul_optimalAlloc` on the support box). -/
theorem ae_sum_mul_le_optimalAlloc (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t) :
    ∀ᵐ t ∂(Measure.pi (valueLaw f (fun _ => 0) h)), ∀ q ∈ feasibleSet (Fin n),
      ∑ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) * q i ≤
        ∑ i, virtualValue (f i) 0 (h i) (hf1 i) (t i) * optimalAlloc f h hf1 t i := by
  filter_upwards [ae_all_iff.2 (ae_mem_Icc hh hfc hfpos hf1)] with t ht q hq
  exact sum_mul_le_sum_mul_optimalAlloc ht hq

/-- **Myerson's optimal auction (regular case).** Under independent values with continuous,
strictly positive densities of mass one on `[0, h i]`, `h i > 0`, and nondecreasing virtual
values on the supports, no mechanism in `IsFeasibleBICIR` earns more expected revenue than the
virtual-score auction. `IsFeasibleBICIR` asks for a measurable feasible allocation, payments
integrable jointly and at every legal fixed own report, Bayesian incentive compatibility and
interim individual rationality, all under the same product law (Myerson 1981, Lemma 3 and §5;
Roughgarden CS364A Lecture 5, §3, for DSIC auctions). -/
theorem integral_sum_pay_le_optimal (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) 0 (h i) (hf1 i)) (Icc 0 (h i)))
    {p x : (Fin n → ℝ) → Fin n → ℝ} (hadm : IsFeasibleBICIR f h p x) :
    ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) ≤
      ∫ t, ∑ i, optimalPay f h hf1 t i ∂(Measure.pi (valueLaw f (fun _ => 0) h)) :=
  integral_sum_pay_le_scorePay (fun j => (continuous_score hh hfc hfpos j).measurable)
    (monotone_score hh hreg) hh hfc hfpos hf1 (ae_sum_mul_le_optimalAlloc hh hfc hfpos) hadm

/-- **Optimal revenue as a greatest element.** Under independent values with continuous,
strictly positive densities of mass one on `[0, h i]`, `h i > 0`, and nondecreasing virtual
values on the supports (regularity), the virtual-score auction's expected revenue is the
greatest expected revenue over the benchmark class `IsFeasibleBICIR`, and the auction attains
it. -/
theorem isGreatest_optimalRevenue (hh : ∀ i, 0 < h i)
    (hfc : ∀ i, ContinuousOn (f i) (Icc 0 (h i)))
    (hfpos : ∀ i, ∀ t ∈ Icc 0 (h i), 0 < f i t)
    (hreg : ∀ i, MonotoneOn (virtualValue (f i) 0 (h i) (hf1 i)) (Icc 0 (h i))) :
    IsGreatest {R | ∃ p x, IsFeasibleBICIR f h p x ∧
        R = ∫ t, ∑ i, x t i ∂(Measure.pi (valueLaw f (fun _ => 0) h))}
      (∫ t, ∑ i, optimalPay f h hf1 t i ∂(Measure.pi (valueLaw f (fun _ => 0) h))) :=
  ⟨⟨optimalAlloc f h hf1, optimalPay f h hf1, isFeasibleBICIR_optimal hh hfc hfpos hreg, rfl⟩,
    by
      rintro R ⟨p, x, hadm, rfl⟩
      exact integral_sum_pay_le_optimal hh hfc hfpos hreg hadm⟩

end Optimal

end MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction
