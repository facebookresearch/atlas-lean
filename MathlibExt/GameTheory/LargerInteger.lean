/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Larger-number play on all positive integers -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.LargerInteger

/-- **Payoff for comparing two positive integers.**
Index $k$ represents the positive integer $k+1$. For first and second indices $k,l$ the
first player receives one if $k>l$, loses one if $k<l$, and receives zero if $k=l$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.23, p. 54, specifies this payment rule. The zero-based indexing is used here. -/
def transfer (k l : ℕ) : ℝ := if l < k then 1 else if k < l then -1 else 0

private theorem abs_transfer (k l : ℕ) : |transfer k l| ≤ 1 := by
  unfold transfer; split_ifs <;> norm_num

private theorem opposite (k l : ℕ) : transfer k l = -transfer l k := by
  unfold transfer; split_ifs <;> first | omega | norm_num

/-- **Expected transfer in the larger-integer game.**
Two players independently choose positive integers. The smaller choice pays one unit to the
larger choice; a tie pays nothing. Index $k\in\mathbb N$ denotes the choice $k+1$, so index
zero denotes one. For countably additive probability laws $\mu,\nu$ on all such indices,
the expected transfer to the first player integrates the signed payment over both choices.
The second player's payoff is its negative; no support bound or moment hypothesis is imposed.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.23, p. 54, specifies the transfer on positive integers. The index shift and
iterated-integral representation of independent mixed play are used here. -/
noncomputable def gain (μ ν : ProbabilityMeasure ℕ) : ℝ :=
  ∫ k, ∫ l, transfer k l ∂(ν : Measure ℕ) ∂(μ : Measure ℕ)

private noncomputable abbrev pure (k : ℕ) := (Measure.dirac k).toProbabilityMeasure

private theorem integrate {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} [IsFiniteMeasure μ] (f : α → ℝ) (h : ∀ a, |f a| ≤ 1) : Integrable f μ :=
  Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1 (ae_of_all _ h)

/-- **An exact pure reply against a law on positive integers.**
In the zero-sum game where the larger positive integer wins one unit and equal choices tie,
let the first player choose $k+1$. Index $l$ of the opposing countably additive law represents
$l+1$. The expected row payoff equals the mass at indices below $k$ minus the mass above $k$;
any atom at $k$ contributes zero.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.23, p. 54, specifies the comparison and tie payments. The strict-tail identity
for a pure reply is derived here. -/
theorem pure_gain_eq (k : ℕ) (ν : ProbabilityMeasure ℕ) :
    gain (Measure.dirac k).toProbabilityMeasure ν =
      (ν : Measure ℕ).real (Iio k) - (ν : Measure ℕ).real (Ioi k) := by
  change (∫ a, ∫ l, transfer a l ∂(ν : Measure ℕ) ∂Measure.dirac k) = _
  rw [integral_dirac]
  have h : transfer k = (Iio k).indicator (1 : ℕ → ℝ) - (Ioi k).indicator 1 := by
    funext l
    rcases lt_trichotomy k l with h | rfl | h
    · simp [transfer, h, h.not_gt, indicator]
    · simp [transfer, indicator]
    · simp [transfer, h, h.not_gt, indicator]
  simp only [h, Pi.sub_apply]
  have i₁ : Integrable ((Iio k).indicator (1 : ℕ → ℝ)) (ν : Measure ℕ) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have i₂ : Integrable ((Ioi k).indicator (1 : ℕ → ℝ)) (ν : Measure ℕ) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  rw [integral_sub i₁ i₂, integral_indicator_one measurableSet_Iio,
    integral_indicator_one measurableSet_Ioi]

private theorem flip (μ ν : ProbabilityMeasure ℕ) : gain μ ν = -gain ν μ := by
  have h : Integrable (Function.uncurry transfer) ((μ : Measure ℕ).prod ν) :=
    integrate _ (fun z => abs_transfer ..)
  unfold gain
  rw [integral_integral_swap h, ← integral_neg]
  apply integral_congr_ae; filter_upwards with l
  rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun k => opposite k l)

private theorem reply_le (ν : ProbabilityMeasure ℕ) (k : ℕ) :
    (∫ l, transfer k l ∂(ν : Measure ℕ)) ≤ 1 :=
  (integral_mono (integrate _ (abs_transfer k)) (integrable_const 1)
    (fun l => le_of_abs_le (abs_transfer k l))).trans_eq (by simp)

private theorem gain_le (μ ν : ProbabilityMeasure ℕ) : gain μ ν ≤ 1 := by
  have hi := (show Integrable (Function.uncurry transfer) ((μ : Measure ℕ).prod ν) from
    integrate _ fun z => abs_transfer ..).integral_prod_left
  exact (integral_mono hi (integrable_const 1) (reply_le ν)).trans_eq (by simp)

private theorem le_gain (μ ν : ProbabilityMeasure ℕ) : -1 ≤ gain μ ν := by
  rw [flip]; linarith [gain_le ν μ]

private theorem tail_zero (ν : ProbabilityMeasure ℕ) :
    Tendsto (fun k : ℕ => (ν : Measure ℕ).real (Ioi k)) atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℕ) univ)).comp
    (tendsto_measure_Iic_atTop (ν : Measure ℕ))
  have cdf : Tendsto (fun k : ℕ => (ν : Measure ℕ).real (Iic k)) atTop (𝓝 1) := by
    simpa [Function.comp_def, measureReal_def] using h
  have eq k : (ν : Measure ℕ).real (Ioi k) = 1 - (ν : Measure ℕ).real (Iic k) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  simpa only [eq, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub cdf

/-- **Pure replies approach a sure win against each fixed law.**
In the two-player game on positive integers the larger choice receives one and ties pay zero.
Fix any countably additive opponent law, using index $k$ for integer $k+1$. As $k$ tends to
infinity, the expected first-player payoff tends to $1$ when the first player chooses $k+1$
with certainty and to $-1$ when the second player does so. These are pointwise limits for a
fixed law, not bounds uniform over all opponents.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.23, p. 54, asks for nonexistence of equilibrium and the two safety values.
The pure-reply limits for arbitrary countably additive laws are proved here. -/
theorem pure_reply_limits (ν : ProbabilityMeasure ℕ) :
    Tendsto (fun k => gain (Measure.dirac k).toProbabilityMeasure ν) atTop (𝓝 1) ∧
    Tendsto (fun k => gain ν (Measure.dirac k).toProbabilityMeasure) atTop (𝓝 (-1)) := by
  have h := tail_zero ν
  have shift : Tendsto (fun k : ℕ => k+1) atTop atTop := tendsto_add_atTop_nat 1
  have lim : Tendsto (fun k : ℕ => gain (pure (k+1)) ν) atTop (𝓝 1) := by
    have eq (k : ℕ) : gain (pure (k+1)) ν =
        1 - (ν : Measure ℕ).real (Ioi k) - (ν : Measure ℕ).real (Ioi (k+1)) := by
      have hi : Iio (k + 1) = Iic k := Set.ext fun _ => Nat.lt_succ_iff
      rw [pure_gain_eq, hi, ← compl_Ioi (a := k), measureReal_compl measurableSet_Ioi,
        probReal_univ]
    simpa only [eq, sub_zero, Function.comp_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h).sub (h.comp shift)
  have row : Tendsto (fun k => gain (pure k) ν) atTop (𝓝 1) := (tendsto_add_atTop_iff_nat 1).mp lim
  exact ⟨row, by simpa only [flip ν] using row.neg⟩

/-- **When the best reply in the larger-integer game is attained.**
Against a fixed countably additive law $\nu$ on positive integers, a first-player law attains
the supremum payoff $1$ exactly when $\nu$ puts all mass below some finite upper bound. Indices
start at zero: index $k$ means the positive integer $k+1$. Regardless of support, if a proposed
first-player law has expected gain less than one then every sufficiently large pure choice
strictly improves that gain. The players choose independently, the higher choice wins one,
and ties pay zero.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.23, p. 54, asks for the equilibrium and security conclusions. The criterion for
attaining the best-reply supremum and the eventual strict improvements are derived here. -/
theorem best_reply_attainment (ν : ProbabilityMeasure ℕ) :
    ((∃ μ, gain μ ν = 1) ↔ ∃ k : ℕ, (ν : Measure ℕ).real (Ioi k) = 0) ∧
      ∀ μ, gain μ ν < 1 → ∀ᶠ k in atTop,
        gain μ ν < gain (Measure.dirac k).toProbabilityMeasure ν := by
  refine ⟨⟨?_, ?_⟩, fun μ h => (pure_reply_limits ν).1.eventually (lt_mem_nhds h)⟩
  · rintro ⟨μ, win⟩
    let f k := ∫ l, transfer k l ∂(ν : Measure ℕ)
    have hi : Integrable f (μ : Measure ℕ) :=
      (show Integrable (Function.uncurry transfer) ((μ : Measure ℕ).prod ν) from
        integrate _ (fun z => abs_transfer z.1 z.2)).integral_prod_left
    have eq := (integral_eq_iff_of_ae_le hi (integrable_const (1 : ℝ))
      (ae_of_all _ (reply_le ν))).mp (by simpa [gain, f] using win)
    obtain ⟨k, hk⟩ := eq.exists
    have pureWin : gain (pure k) ν = 1 := (integral_dirac f k).trans hk
    rw [pure_gain_eq] at pureWin
    have upper := measureReal_mono (μ := (ν : Measure ℕ)) (subset_univ (Iio k))
    rw [probReal_univ] at upper
    exact ⟨k, le_antisymm (by linarith) measureReal_nonneg⟩
  · rintro ⟨k, hk⟩
    refine ⟨pure (k + 1), ?_⟩
    rw [pure_gain_eq, show Iio (k+1) = Iic k from Set.ext fun _ => Nat.lt_succ_iff,
      ← compl_Ioi (a := k), measureReal_compl measurableSet_Ioi, probReal_univ, hk]
    have h := measureReal_mono (μ := (ν : Measure ℕ)) (Ioi_subset_Ioi (Nat.le_succ k))
    rw [hk] at h
    simp [le_antisymm h measureReal_nonneg]

/-- **The two safety values in row-payoff units.**
Both players choose independently from all countably additive laws on positive integers; the
higher integer wins one and equal integers tie. Let $G(\mu,\nu)$ be the first player's expected
gain. For every fixed row law the infimum over columns is $-1$, and for every fixed column law
the supremum over rows is $1$. Thus the lower value $\sup_\mu\inf_\nu G$ is $-1$ and the upper
value $\inf_\nu\sup_\mu G$ is $1$. Because the second player's own gain is $-G$, the guaranteed
lower payoff in each player's own units is $-1$. A single opposing reply need not attain an
inner extremum. The index $k$ encodes the positive integer $k+1$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.23, p. 54, asks for safety values $-1$ and $1$; Definition 2.2.1, p. 37, uses the
first player's payoff for both. The pointwise infima and suprema for general mixed laws, and
the translation back to each player's own gain, are derived here. -/
theorem security_values :
    (∀ μ, (⨅ ν, gain μ ν) = -1) ∧ (∀ ν, (⨆ μ, gain μ ν) = 1) ∧
      (⨆ μ, ⨅ ν, gain μ ν) = -1 ∧ (⨅ ν, ⨆ μ, gain μ ν) = 1 ∧
      (⨆ ν, ⨅ μ, -gain μ ν) = -1 := by
  let : Nonempty (ProbabilityMeasure ℕ) := ⟨pure 0⟩
  have lower μ : (⨅ ν, gain μ ν) = -1 := by
    refine le_antisymm ?_ (le_ciInf (le_gain μ))
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds (pure_reply_limits μ).2
    exact fun k => ciInf_le ⟨-1, Set.forall_mem_range.mpr (le_gain μ)⟩ (pure k)
  have upper ν : (⨆ μ, gain μ ν) = 1 := by
    refine le_antisymm (ciSup_le fun μ => gain_le μ ν) ?_
    apply le_of_tendsto_of_tendsto' (pure_reply_limits ν).1 tendsto_const_nhds
    exact fun k => le_ciSup ⟨1, Set.forall_mem_range.mpr (fun μ => gain_le μ ν)⟩ (pure k)
  refine ⟨lower, upper, by simp [lower], by simp [upper], ?_⟩
  simp only [← flip, lower, ciSup_const]

/-- **The mixed larger-integer game in strategic form.**
Each player's action is a countably additive probability law on the positive integers, coded
by $k\in\mathbb N$ for $k+1$. The choices are independent. When the integers differ the larger
receives one from the smaller; a tie transfers nothing. The first player (Boolean false)
receives the expected signed transfer, the second (true) its negative.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.23, p. 54, gives the pure game and asks about Nash equilibrium. The mixed strategic
form with all countably additive laws is defined here. -/
noncomputable def game : StrategicGame Bool (fun _ => ProbabilityMeasure ℕ) where
  payoff i σ := if i then -gain (σ false) (σ true) else gain (σ false) (σ true)
  strategy_nonempty _ := ⟨(Measure.dirac (0 : ℕ)).toProbabilityMeasure⟩

/-- **A finite pure deviation rules out mixed Nash equilibrium.**
In the zero-sum larger-integer game, take any pair of independent countably additive laws on
all positive integers. One player can strictly improve their own expected gain by changing to
a single positive integer while the other law is held fixed. Hence no profile of such laws
is a Nash equilibrium. The larger number wins one, a tie pays zero, and a natural index $k$
represents the integer $k+1$; false denotes the first player and true the second.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.23, p. 54, asks for the nonexistence of Nash equilibrium. The strictly improving
pure deviation at every mixed profile is proved here. -/
theorem no_mixed_nash (σ : Bool → ProbabilityMeasure ℕ) :
    (∃ i k, game.payoff i σ <
      game.payoff i (Function.update σ i (Measure.dirac k).toProbabilityMeasure)) ∧
      ¬ game.IsNash σ := by
  suffices dev : ∃ i k, game.payoff i σ < game.payoff i (Function.update σ i (pure k)) by
    refine ⟨dev, fun h => ?_⟩
    obtain ⟨i, k, hk⟩ := dev
    exact ((game.isNash_iff_update_le σ).mp h i (pure k)).not_gt hk
  by_cases h : gain (σ false) (σ true) < 1
  · obtain ⟨k, hk⟩ := ((pure_reply_limits (σ true)).1.eventually (lt_mem_nhds h)).exists
    exact ⟨false, k, by simpa [game] using hk⟩
  · have lt : -1 < gain (σ false) (σ true) := by linarith
    obtain ⟨k, hk⟩ := ((pure_reply_limits (σ false)).2.eventually (gt_mem_nhds lt)).exists
    exact ⟨true, k, by simpa [game] using neg_lt_neg hk⟩

end MathlibExt.GameTheory.LargerInteger
