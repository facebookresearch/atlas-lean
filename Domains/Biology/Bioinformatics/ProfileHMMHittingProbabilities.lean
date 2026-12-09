/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.HMM.HMMLogo
import MathlibExt.Probability.Distributions.NegativeBinomialTrials
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Insert exits and expected contributions in profile HMMs

We use the complete-walk law of `Cslib.Bioinformatics.HMM.ProfileHMM.hit_contrib`.
Walks start at begin and terminate at end. In a stochastic profile, `hit` is the probability
that a complete walk visits the state at least once after begin. Match and delete nodes are
numbered `1, …, L`, and the internal inserts are `1, …, L - 1`.
That theorem gives the initial and forward hitting probabilities, their Plan7 specialization,
match and insert contributions, the linear-time forward pass, and the expected length and
logo width. Here the insert-to-match factor is computed at a finite horizon and as a sum over
all possible numbers of self-loops. The one-step visit balances use the *number* of visits
rather than the probability of at least one visit. Grouping walks by their insert letter count
recovers the first moment of the geometric distribution.

Source: B. Schuster-Böckler, J. Schultz and S. Rahmann, “HMM Logos for visualization of protein
families”, BMC Bioinformatics 5:7 (2004), Definitions 1–2, Propositions 1–3 and HMM Logo layout.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Bioinformatics.ProfileHMMHittingProbabilities

open Cslib.Bioinformatics.HMM
open ProfileHMM

variable {L : ℕ} {α : Type*} (h : ProfileHMM L α ℝ)

/-- The insert-to-match fraction `A(I,M)/(1-A(I,I))` at node `i`, the source's `μ` for node
`i + 1`. Division is real division, including the convention `x / 0 = 0`.
Source: Schuster-Böckler, Schultz and Rahmann (2004), Proposition 1. -/
noncomputable def matchExit (i : ℕ) : ℝ := h.trans i .I .M / (1 - h.trans i .I .I)

/-- Starting in an insert state, the transition weight for a match exit within `n` transitions:
zero at horizon zero, then a direct exit or a self-loop with one fewer transition left.
Source: first-step decomposition in Schuster-Böckler, Schultz and Rahmann (2004), Proposition 1. -/
noncomputable def matchExitWithin (i : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => h.trans i .I .M + h.trans i .I .I * matchExitWithin i n

/-- The exact finite-horizon insert-to-match mass sums the weights for `0, …, n - 1` loops.
Source: finite-horizon form of Schuster-Böckler, Schultz and Rahmann (2004), Proposition 1. -/
theorem matchExitWithin_eq_sum (i n : ℕ) :
    matchExitWithin h i n = ∑ k ∈ Finset.range n, h.trans i .I .I ^ k * h.trans i .I .M := by
  induction n with
  | zero => simp [matchExitWithin]
  | succ n ih =>
    rw [matchExitWithin, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, one_mul, pow_succ', mul_assoc, add_comm]

/-- A completed walk starting at insert with `k` loops followed by a match exit has weight
`q ^ k * A(I,M)` times that of its continuation from the next match.
Source: transition products in Schuster-Böckler, Schultz and Rahmann (2004), Proposition 1. -/
theorem walkFrom_insert_exit_match (i k : ℕ) (w : List ProfileState) :
    h.walkFrom (.I, i) (List.replicate k .I ++ .M :: w) =
      (h.trans i .I .I ^ k * h.trans i .I .M) * h.walkFrom (.M, i + 1) w := by
  induction k with
  | zero => simp [walkFrom, next]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, walkFrom,
      show next (.I, i) .I = (.I, i) by simp [next], ih, pow_succ']
    ring

variable {h} (hs : h.IsStochastic) {i : ℕ}
include hs

/-- At an internal insert with loop probability `q`, the horizon-`n` mass is `(1-q^n) μ`.
Source: finite geometric sum for Schuster-Böckler, Schultz and Rahmann (2004), Proposition 1. -/
theorem matchExitWithin_closed (hi : 1 ≤ i) (hiL : i < L) (n : ℕ) :
    matchExitWithin h i n = (1 - h.trans i .I .I ^ n) * matchExit h i := by
  have hden := (sub_pos.mpr (hs.self_lt_one i hi hiL)).ne'
  have hcancel : matchExit h i * (1 - h.trans i .I .I) = h.trans i .I .M :=
    div_mul_cancel₀ _ hden
  induction n with
  | zero => simp [matchExitWithin]
  | succ n ih =>
    rw [matchExitWithin, ih, pow_succ]
    linarith only [hcancel]

/-- At a finite horizon, exits from insert to match, exits to delete, and paths still looping
have total probability one. Source: insert-row balance in Schuster-Böckler, Schultz and Rahmann
(2004), Background and Proposition 1. -/
theorem insert_exit_partition (hi : 1 ≤ i) (hiL : i < L) (n : ℕ) :
    matchExitWithin h i n + (∑ k ∈ Finset.range n, h.trans i .I .I ^ k * h.trans i .I .D) +
      h.trans i .I .I ^ n = 1 := by
  rw [matchExitWithin_eq_sum]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
    linarith only [ih, congrArg (fun x : ℝ => h.trans i .I .I ^ n * x)
      (hs.sum_eq_one i hiL .I (by omega))]

/-- The match exit probabilities for exactly `k` insert loops form a convergent series with
sum `μ`. Source: Schuster-Böckler, Schultz and Rahmann (2004), Proposition 1. -/
theorem hasSum_insert_exit_match (hi : 1 ≤ i) (hiL : i < L) :
    HasSum (fun k : ℕ => h.trans i .I .I ^ k * h.trans i .I .M) (matchExit h i) := by
  have hq := hs.nonneg i hiL .I .I (by omega)
  have habs : |h.trans i .I .I| < 1 := by rw [abs_of_nonneg hq]; exact hs.self_lt_one i hi hiL
  simpa only [matchExit, div_eq_inv_mul] using
    (hasSum_geometric_of_abs_lt_one habs).mul_right (h.trans i .I .M)

/-- Summing all insert-loop prefixes followed by a match and a fixed suffix multiplies the
suffix's walk weight by `μ`. Source: Schuster-Böckler, Schultz and Rahmann (2004), Proposition 1. -/
theorem hasSum_walkFrom_insert_exit_match (hi : 1 ≤ i) (hiL : i < L) (w : List ProfileState) :
    HasSum (fun k => h.walkFrom (.I, i) (List.replicate k .I ++ .M :: w))
      (matchExit h i * h.walkFrom (.M, i + 1) w) := by
  simpa only [walkFrom_insert_exit_match] using
    (hasSum_insert_exit_match hs hi hiL).mul_right (h.walkFrom (.M, i + 1) w)

/-- For an internal insert in an `IsStochastic` profile, the self-loop probability `q = A(I,I)`
is less than one, and `μ` is the unique solution of the first-step balance `x = A(I,M) + q x`.
Source: insert exit in Schuster-Böckler, Schultz and Rahmann (2004), Proposition 1. -/
theorem matchExit_balance_iff (hi : 1 ≤ i) (hiL : i < L) (x : ℝ) :
    x = h.trans i .I .M + h.trans i .I .I * x ↔ x = matchExit h i := by
  rw [matchExit, eq_div_iff (sub_pos.mpr (hs.self_lt_one i hi hiL)).ne']
  constructor <;> intro hx <;> linarith only [hx]

/-- In an `IsStochastic` Plan7 profile, a delete cannot enter an insert. Starting at an internal
insert, the path exits to the next match with probability one because its self-loop has `q < 1`
and Plan7 forbids an exit to delete.
Source: Schuster-Böckler, Schultz and Rahmann (2004), Background and Proposition 1. -/
theorem plan7_insert_exit (hp : h.IsPlan7) (hi : 1 ≤ i) (hiL : i < L) :
    h.trans i .D .I = 0 ∧ matchExit h i = 1 := by
  refine ⟨hp.no_DI i, ((matchExit_balance_iff hs hi hiL 1).mp ?_).symm⟩
  have hrow := hs.sum_eq_one i hiL .I (by omega)
  rw [hp.no_ID] at hrow
  linarith

section FiniteAlphabet

variable [Finite α]

/-- Truncating the insert-to-match exit at `n` transitions undercounts the next match by
`h(I) q^n μ`. Source: finite-horizon form of Schuster-Böckler, Schultz and Rahmann (2004),
Proposition 1. -/
theorem forward_match_truncation (hi : 1 ≤ i) (hiL : i < L) (n : ℕ) :
    h.hit .M (i + 1) - (h.hit .M i * h.trans i .M .M + h.hit .D i * h.trans i .D .M +
      h.hit .I i * matchExitWithin h i n) = h.hit .I i * h.trans i .I .I ^ n * matchExit h i := by
  let := Fintype.ofFinite α
  obtain ⟨-, -, -, -, hstep, -⟩ := hit_contrib h hs (fun _ => 0)
  rw [(hstep i hi hiL).2, matchExitWithin_closed hs hi hiL, matchExit]
  ring

/-- Every state's hitting weight after the begin state lies in `[0,1]` for a stochastic profile.
Source: Schuster-Böckler, Schultz and Rahmann (2004), Definition 1. -/
theorem hit_mem_unitInterval (s : ProfileState) (j : ℕ) : h.hit s j ∈ Set.Icc 0 1 := by
  let := Fintype.ofFinite α
  obtain ⟨⟨hnorm, hw⟩, -⟩ := hit_contrib h hs (fun _ => 0)
  let f (w : List ProfileState) := if (s, j) ∈ visitsFrom (.M, 0) w then h.walkProb w else 0
  have hf (w) : 0 ≤ f w := by dsimp [f]; split <;> simp [hw]
  have hle (w) : f w ≤ h.walkProb w := by dsimp [f]; split <;> simp [hw]
  have hsum : Summable f := Summable.of_nonneg_of_le hf hle hnorm.summable
  exact ⟨tsum_nonneg hf, (hsum.tsum_le_tsum hle hnorm.summable).trans_eq hnorm.tsum_eq⟩

/-- Insert visit mass equals first-entry mass plus self-loop inflow; for the next match or
silent delete, inflow is the sum of visits to each predecessor times its transition probability.
Source: balance form of Schuster-Böckler, Schultz and Rahmann (2004), Propositions 1–2. -/
theorem visit_balances (hi : 1 ≤ i) (hiL : i < L) :
    h.contrib .I i = h.hit .I i + h.contrib .I i * h.trans i .I .I ∧
    ∀ t : ProfileState, t ≠ .I → h.hit t (i + 1) = h.hit .M i * h.trans i .M t +
      h.hit .D i * h.trans i .D t + h.contrib .I i * h.trans i .I t := by
  let := Fintype.ofFinite α
  obtain ⟨-, -, hd, -, hrec, -, -, -, hc, -⟩ := hit_contrib h hs (fun _ => 0)
  obtain ⟨hentry, hnext⟩ := hrec i hi hiL
  have hc' := (hc i hi hiL).2.1
  have hmul := (eq_div_iff (sub_pos.mpr (hs.self_lt_one i hi hiL)).ne').mp hc'
  have hocc : h.contrib .I i = h.hit .I i + h.contrib .I i * h.trans i .I .I := by
    linarith only [hmul]
  have hm : h.hit .M (i + 1) = h.hit .M i * h.trans i .M .M + h.hit .D i * h.trans i .D .M +
      h.contrib .I i * h.trans i .I .M := by rw [hnext, hc']; ring
  refine ⟨hocc, ?_⟩
  intro t ht
  cases t with
  | M => exact hm
  | I => exact (ht rfl).elim
  | D =>
    have row (s : ProfileState) : h.trans i s .D = 1 - h.trans i s .M - h.trans i s .I := by
      linarith only [hs.sum_eq_one i hiL s (by omega)]
    rw [hd (i + 1) (by omega) hiL, hm, row .M, row .D, row .I]
    linarith only [hd i hi hiL.le, hentry, hocc]

omit [Finite α] in
/-- The geometric first-moment series for a visited insert, indexed by the emitted count `k`,
has sum `1/(1-q)`; the zeroth term is zero. Source: Schuster-Böckler, Schultz and Rahmann
(2004), Proposition 2. -/
theorem hasSum_insert_mean (hi : 1 ≤ i) (hiL : i < L) :
    HasSum (fun k : ℕ => (k : ℝ) * (1 - h.trans i .I .I) * h.trans i .I .I ^ (k - 1))
      (1 / (1 - h.trans i .I .I)) := by
  have hq := hs.nonneg i hiL .I .I (by omega)
  have hm := ProbabilityTheory.hasSum_mul_geometricTrialsPMF (sub_pos.mpr (hs.self_lt_one i hi hiL))
    (by linarith : 1 - h.trans i .I .I ≤ 1)
  convert hm using 1
  funext k
  cases k <;> simp [ProbabilityTheory.geometricTrialsPMF, mul_assoc]

/-- The expected insert contribution is the hitting probability times the geometric first
moment, equivalently the sum over positive counts of count times its complete-walk mass.
Source: Schuster-Böckler, Schultz and Rahmann (2004), Definition 2 and Proposition 2. -/
theorem insert_contribution_series (hi : 1 ≤ i) (hiL : i < L) :
    h.contrib .I i = h.hit .I i * ∑' k : ℕ,
      (k : ℝ) * (1 - h.trans i .I .I) * h.trans i .I .I ^ (k - 1) ∧
    HasSum (fun k : ℕ => (k : ℝ) * ∑' w,
      if letters .I i w = k then h.walkProb w else 0) (h.contrib .I i) := by
  let := Fintype.ofFinite α
  obtain ⟨-, -, -, -, -, -, -, -, hc, -⟩ := hit_contrib h hs (fun _ => 0)
  obtain ⟨hlaw, hmean, -⟩ := hc i hi hiL
  have hm := hasSum_insert_mean hs hi hiL
  have hval : h.hit .I i * (1 / (1 - h.trans i .I .I)) = h.contrib .I i := by rw [hmean]; ring
  refine ⟨by rw [hm.tsum_eq, hval], ?_⟩
  rw [← hval]
  convert hm.mul_left (h.hit .I i) using 1
  funext k
  cases k with
  | zero => simp
  | succ k => rw [hlaw]; simp only [Nat.add_sub_cancel]; ring

/-- The complete-walk expected length is the sum of match hitting probabilities and the
hit-weighted geometric first moments of the internal inserts. Source: Schuster-Böckler, Schultz
and Rahmann (2004), Propositions 2–3. -/
theorem expectedLength_eq_geometric :
    h.expectedLength = ∑ i ∈ Finset.Icc 1 L, h.hit .M i +
      ∑ i ∈ Finset.Icc 1 (L - 1), h.hit .I i * ∑' k : ℕ,
        (k : ℝ) * (1 - h.trans i .I .I) * h.trans i .I .I ^ (k - 1) := by
  let := Fintype.ofFinite α
  obtain ⟨-, -, -, -, -, -, -, -, -, hlen, -⟩ := hit_contrib h hs (fun _ => 0)
  rw [hlen]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hi₁, hiL⟩ := Finset.mem_Icc.mp hi
  rw [(hasSum_insert_mean hs hi₁ (by omega)).tsum_eq]
  ring

end FiniteAlphabet

/-- The excess of an internal insert stack's width over its hit shading is the expected number
of repeat visits, `c(I) q`. Source: Schuster-Böckler, Schultz and Rahmann (2004), HMM Logo layout.
-/
theorem insertStack_repeatWidth [Fintype α] (π : α → ℝ) (hi : 1 ≤ i) (hiL : i < L) :
    (h.logoStack π .I i).width - (h.logoStack π .I i).hitWidth =
      h.contrib .I i * h.trans i .I .I := by
  change h.contrib .I i - h.hit .I i = _
  linarith only [(visit_balances hs hi hiL).1]

end Domains.Biology.Bioinformatics.ProfileHMMHittingProbabilities
