/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Probability.HoeffdingBounded

/-!
# Selecting the best candidate by repeated trials

Candidates `0, …, m - 1`, with `m > 0`, are each tested `t` times on a probability space
`(Ω, μ)`: `accept i j ω` says whether the `j`-th run of the test on candidate `i` accepts at the
outcome `ω`. A candidate's success count is the number of its accepting runs, and its empirical
frequency `p̂ᵢ` is that count divided by `t` (`0` when `t = 0`, as `x / 0 = 0` in Lean). The
selection procedure returns a candidate whose success count is maximal, ties broken arbitrarily:
`sel ω` is any such candidate. Probabilities are `μ.real`, which on a set that need not be
measurable is its outer measure.

`BestCandidate.selection_by_trials` states the selection lemma for real numbers `pᵢ`, `ε` and `η`:

1. if each estimate satisfies `|p̂ᵢ - pᵢ| ≤ ε` except with probability at most `η`, then the
   selected candidate `sel ω` satisfies `maxᵢ pᵢ - 2ε ≤ p (sel ω)` except with probability at
   most `m η`. This needs no independence and no measurability;
2. if `0 ≤ ε` and, for each candidate `i`, its runs are measurable, mutually independent and each
   accept with probability `pᵢ`, then Hoeffding's inequality bounds each probability
   `P(ε < |p̂ᵢ - pᵢ|)` by `2 exp (-2 t ε²)`, so `η = 2 exp (-2 t ε²)` may be taken. Runs of
   different candidates may depend on each other arbitrarily.

On the event that every estimate is `ε`-accurate, the selected candidate's value is at least its
estimate minus `ε`, which is at least the best candidate's estimate minus `ε`, hence at least the
best value minus `2ε`; a union bound over the `m` candidates gives `m η`. Hoeffding's inequality
for averages, applied to the acceptance indicators of a candidate's runs, bounds the two tails of
`p̂ᵢ - pᵢ`: `MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le` the upper tail,
and `MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_le_neg_le` the lower one.

## Main results

* `BestCandidate.selection_by_trials`: the selection lemma, with the Hoeffding bound.
* `BestCandidate.selection_of_accurate_estimates`: the selection lemma for runs of known
  acceptance probabilities, with the Hoeffding bound on each estimate.

## References

* E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the
  Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
  1079–1105, Section 3, Algorithm 1 and Theorem 6: the selection step for independent rewards in
  `[0, 1]`, each of `n` arms sampled `(4/ε²) ln (2n/δ)` times, with the guarantee that an arm of
  largest empirical mean is within `ε` of the best with probability at least `1 - δ` (their `ε` is
  the `2ε` here); there is no `η` form.
* O. Goldreich, *Computational Complexity: A Conceptual Perspective*, the author's draft of the
  appendices, May 2007 (published by Cambridge University Press, 2008), Appendix D.1.2.3
  (Hoeffding's inequality, Eq. (D.6)) and D.1.2.4 (`(ε, δ)`-approximations): ingredients of the
  proof; the selection step, a union bound over the candidates, is not stated there.
* R. Impagliazzo, *Hard-Core Distributions for Somewhat Hard Problems*, Proceedings of the 36th
  Annual IEEE Symposium on Foundations of Computer Science (FOCS), 1995, for a related rule: the
  proof of its Corollary 1 keeps the element of a list that agrees with the oracle on more than a
  `.75` fraction of random samples, a threshold rather than the maximum used here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset

namespace Cslib.Crypto.Framework.BestCandidate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

-- The selection step: if every estimate `q k` is within `ε` of `p k` and `q i` is a largest
-- estimate, then `p i` is at least the largest `p k` minus `2 * ε`.
theorem sup'_sub_two_mul_le_of_abs_sub_le {ι : Type*} [Fintype ι] [Nonempty ι] {p q : ι → ℝ}
    {ε : ℝ} {i : ι} (hq : ∀ k, |q k - p k| ≤ ε) (hi : ∀ k, q k ≤ q i) :
    univ.sup' univ_nonempty p - 2 * ε ≤ p i := by
  obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' univ_nonempty p
  rw [hk]
  linarith [(abs_sub_le_iff.1 (hq k)).2, (abs_sub_le_iff.1 (hq i)).1, hi k]

-- The selection step for random estimates, with no independence and no measurability: if each
-- estimate `q k` misses `p k` by more than `ε` with probability at most `η`, then the candidate of
-- a largest estimate misses the largest `p k` by more than `2 * ε` with probability at most
-- `card ι * η` (a union bound).
theorem measureReal_lt_sup'_sub_two_mul_le [IsFiniteMeasure μ] {ι : Type*} [Fintype ι]
    [Nonempty ι] {p : ι → ℝ} {q : ι → Ω → ℝ} {ε η : ℝ} {sel : Ω → ι}
    (hsel : ∀ ω k, q k ω ≤ q (sel ω) ω) (hη : ∀ k, μ.real {ω | ε < |q k ω - p k|} ≤ η) :
    μ.real {ω | p (sel ω) < univ.sup' univ_nonempty p - 2 * ε} ≤ Fintype.card ι * η := by
  calc μ.real {ω | p (sel ω) < univ.sup' univ_nonempty p - 2 * ε}
      ≤ μ.real (⋃ k, {ω | ε < |q k ω - p k|}) := by
        refine measureReal_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
        by_contra! h
        exact (sup'_sub_two_mul_le_of_abs_sub_le h (hsel ω)).not_gt hω
    _ ≤ ∑ k, μ.real {ω | ε < |q k ω - p k|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _k : ι, η := sum_le_sum fun k _ => hη k
    _ = Fintype.card ι * η := by rw [sum_const, card_univ, nsmul_eq_mul]

-- Hoeffding's inequality for the empirical frequency of `t` independent runs of a test that each
-- accept with probability `p`: the two-sided bound for the acceptance indicators bounds both of
-- its tails.
theorem measureReal_lt_abs_card_div_sub_le [IsProbabilityMeasure μ] {t : ℕ}
    {X : Fin t → Ω → Bool} {p ε : ℝ} (hmeas : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hp : ∀ j, μ.real {ω | X j ω} = p) (hε : 0 ≤ ε) :
    μ.real {ω | ε < |(#{j | X j ω} : ℝ) / t - p|} ≤ 2 * exp (-2 * t * ε ^ 2) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · calc _ ≤ 1 := measureReal_le_one
      _ ≤ 2 * exp (-2 * ((0 : ℕ) : ℝ) * ε ^ 2) := by norm_num
  have htpos : (0 : ℝ) < t := Nat.cast_pos.2 ht
  -- The acceptance indicators of the runs: independent, measurable, with values in `[0, 1]`.
  set g : Bool → ℝ := fun b => if b then 1 else 0 with hg
  have hgm : Measurable g := measurable_of_countable g
  have hZind : iIndepFun (fun j ω => g (X j ω)) μ := hind.comp (fun _ => g) fun _ => hgm
  have hZmeas : ∀ j, AEMeasurable (fun ω => g (X j ω)) μ := fun j =>
    (hgm.comp (hmeas j)).aemeasurable
  have hZrange : ∀ j, ∀ᵐ ω ∂μ, g (X j ω) ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    ae_of_all _ fun ω => by by_cases h : X j ω <;> simp [hg, h]
  have hcount : ∀ ω, ∑ j, g (X j ω) = (#{j | X j ω} : ℝ) := fun ω => by
    rw [natCast_card_filter]
  have hmean : ∀ j, ∫ ω, g (X j ω) ∂μ = p := fun j => by
    have hind1 : (fun ω => g (X j ω)) = Set.indicator {ω | X j ω} 1 := by
      ext ω
      by_cases h : X j ω <;> simp [hg, h]
    rw [hind1, integral_indicator_one (s := {ω | X j ω}) ((hmeas j) (measurableSet_singleton true)),
      hp j]
  have havg : ∀ ω, (1 / (t : ℝ)) * ∑ j, g (X j ω) = (#{j | X j ω} : ℝ) / t := fun ω => by
    rw [hcount ω]
    ring
  have hmeanavg : (1 / (t : ℝ)) * ∑ j : Fin t, ∫ ω, g (X j ω) ∂μ = p := by
    simp only [hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  calc μ.real {ω | ε < |(#{j | X j ω} : ℝ) / t - p|}
      ≤ μ.real {ω | ε ≤ |(1 / (t : ℝ)) * ∑ j, g (X j ω) -
          (1 / (t : ℝ)) * ∑ j, ∫ ω, g (X j ω) ∂μ|} := by
        refine measureReal_mono fun ω hω => ?_
        rw [Set.mem_ofPred_eq, havg, hmeanavg]
        exact hω.le
    _ ≤ 2 * exp (-2 * t * ε ^ 2 / (1 - 0) ^ 2) :=
        MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hZind hZmeas
          hZrange hε
    _ = 2 * exp (-2 * t * ε ^ 2) := by norm_num

/-- **Selecting the best candidate by repeated trials.** Let `m > 0` candidates `i : Fin m` each
be tested `t` times on a probability space `(Ω, μ)`, where `accept i j ω` says whether the `j`-th
run of the test on candidate `i` accepts at `ω`. Let `p̂ᵢ ω` be the empirical frequency of
candidate `i`, the number of its accepting runs divided by `t` (`0` when `t = 0`, as `x / 0 = 0`
in Lean), and let `sel ω` be a candidate whose number of accepting runs is maximal, ties broken
arbitrarily. For all real numbers `pᵢ` and `ε`, with `μ.real` as the probability (the outer
measure on a set that need not be measurable), and `maxᵢ pᵢ` the largest `pᵢ`:

1. for every real `η`, if `μ.real {ω | ε < |p̂ᵢ ω - pᵢ|} ≤ η` for every `i`, then
   `μ.real {ω | p (sel ω) < maxᵢ pᵢ - 2 ε} ≤ m η`, with no independence assumed;
2. if `0 ≤ ε` and, for each `i`, the runs `accept i j` are measurable, mutually independent
   over `j` and each accept with probability `pᵢ`, then `μ.real {ω | ε < |p̂ᵢ ω - pᵢ|}` is at
   most `2 exp (-2 t ε²)` for every `i` (Hoeffding's inequality), and so
   `μ.real {ω | p (sel ω) < maxᵢ pᵢ - 2 ε} ≤ m (2 exp (-2 t ε²))`. Runs of different candidates
   may depend on each other arbitrarily.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, Section 3, Algorithm 1 and Theorem 6, for independent rewards in `[0, 1]`: each of `n`
arms is sampled `(4/ε²) ln (2n/δ)` times, and an arm of largest empirical mean is within `ε` of
the best with probability at least `1 - δ` (their `ε` is the `2ε` here); there is no `η` form.

Ingredients: O. Goldreich, *Computational Complexity: A Conceptual Perspective*, the author's
draft of the appendices, May 2007 (published by Cambridge University Press, 2008), Appendix
D.1.2.3 (Hoeffding's inequality, Eq. (D.6)) and D.1.2.4 (`(ε, δ)`-approximations); the selection
step, a union bound over the candidates, is not stated there. -/
theorem selection_by_trials [IsProbabilityMeasure μ] {m t : ℕ} [NeZero m]
    {accept : Fin m → Fin t → Ω → Bool} {sel : Ω → Fin m} (p : Fin m → ℝ) (ε : ℝ)
    (hsel : ∀ ω i, #{j | accept i j ω} ≤ #{j | accept (sel ω) j ω}) :
    (∀ η : ℝ, (∀ i, μ.real {ω | ε < |(#{j | accept i j ω} : ℝ) / t - p i|} ≤ η) →
      μ.real {ω | p (sel ω) < univ.sup' univ_nonempty p - 2 * ε} ≤ m * η) ∧
    (0 ≤ ε → (∀ i j, Measurable (accept i j)) → (∀ i, iIndepFun (accept i) μ) →
      (∀ i j, μ.real {ω | accept i j ω} = p i) →
      (∀ i, μ.real {ω | ε < |(#{j | accept i j ω} : ℝ) / t - p i|} ≤
        2 * exp (-2 * t * ε ^ 2)) ∧
      μ.real {ω | p (sel ω) < univ.sup' univ_nonempty p - 2 * ε} ≤
        m * (2 * exp (-2 * t * ε ^ 2))) := by
  have hsel' : ∀ ω i, (#{j | accept i j ω} : ℝ) / t ≤ (#{j | accept (sel ω) j ω} : ℝ) / t :=
    fun ω i => div_le_div_of_nonneg_right (by exact_mod_cast hsel ω i) (Nat.cast_nonneg t)
  have step : ∀ η : ℝ, (∀ i, μ.real {ω | ε < |(#{j | accept i j ω} : ℝ) / t - p i|} ≤ η) →
      μ.real {ω | p (sel ω) < univ.sup' univ_nonempty p - 2 * ε} ≤ m * η := fun η hη => by
    simpa using measureReal_lt_sup'_sub_two_mul_le (μ := μ) hsel' hη
  refine ⟨step, fun hε hmeas hind hp => ?_⟩
  have hfail : ∀ i, μ.real {ω | ε < |(#{j | accept i j ω} : ℝ) / t - p i|} ≤
      2 * exp (-2 * t * ε ^ 2) :=
    fun i => measureReal_lt_abs_card_div_sub_le (hmeas i) (hind i) (hp i) hε
  exact ⟨hfail, step _ hfail⟩

/-- **Selecting the best candidate by repeated trials, from accurate estimates.** Let `m > 0`
candidates `i : Fin m` each be tested `t` times on a probability space `(Ω, μ)`, where
`accept i j ω` says whether the `j`-th run of the test on candidate `i` accepts at `ω`, and let
each run on candidate `i` accept with probability `pᵢ`. Let `p̂ᵢ ω` be the empirical frequency of
candidate `i`, the number of its accepting runs divided by `t` (`0` when `t = 0`, as `x / 0 = 0`
in Lean), and let `sel ω` be a candidate whose number of accepting runs is maximal, ties broken
arbitrarily. For every real `ε`, with `μ.real` as the probability (the outer measure on a set that
need not be measurable), and `maxᵢ pᵢ` the largest `pᵢ`:

1. for every real `η`, if `μ.real {ω | ε < |p̂ᵢ ω - pᵢ|} ≤ η` for every `i`, then
   `μ.real {ω | p (sel ω) < maxᵢ pᵢ - 2 ε} ≤ m η`; no independence is assumed;
2. if `0 ≤ ε` and, for each `i`, the runs `accept i j` are measurable and mutually independent
   over `j`, then `μ.real {ω | ε < |p̂ᵢ ω - pᵢ|} ≤ 2 exp (-2 t ε²)` for every `i` (Hoeffding's
   inequality). Runs of different candidates may depend on each other arbitrarily.

This is `selection_by_trials` with its final combined bound `m (2 exp (-2 t ε²))` left out, and
with the acceptance probabilities `pᵢ` fixed for both parts. -/
theorem selection_of_accurate_estimates [IsProbabilityMeasure μ] {m t : ℕ} [NeZero m]
    {accept : Fin m → Fin t → Ω → Bool} {sel : Ω → Fin m} (p : Fin m → ℝ) (ε : ℝ)
    (hsel : ∀ ω i, #{j | accept i j ω} ≤ #{j | accept (sel ω) j ω})
    (hp : ∀ i j, μ.real {ω | accept i j ω} = p i) :
    (∀ η : ℝ, (∀ i, μ.real {ω | ε < |(#{j | accept i j ω} : ℝ) / t - p i|} ≤ η) →
      μ.real {ω | p (sel ω) < univ.sup' univ_nonempty p - 2 * ε} ≤ m * η) ∧
    (0 ≤ ε → (∀ i j, Measurable (accept i j)) → (∀ i, iIndepFun (accept i) μ) →
      ∀ i, μ.real {ω | ε < |(#{j | accept i j ω} : ℝ) / t - p i|} ≤
        2 * exp (-2 * t * ε ^ 2)) :=
  have h := selection_by_trials (μ := μ) p ε hsel
  ⟨h.1, fun hε hmeas hind => (h.2 hε hmeas hind hp).1⟩

end Cslib.Crypto.Framework.BestCandidate
