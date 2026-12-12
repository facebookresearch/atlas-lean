/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.RandomSubset
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-!
# The first element of a random subset of `Fin n`

A random subset `R` of `{0, …, n - 1}` that contains each `i` independently with probability
`p i` (`randomSubsetLaw p`, encoded by the indicator `ω : Fin n → Bool` of `R`) has a least
element, the first `i` with `ω i = true`, unless it is empty. Its law is that of the first success
in independent trials with success probabilities `p 0, p 1, …, p (n - 1)`: `i` is the least element
with probability `p i ∏_{j < i} (1 - p j)`, and `R` is empty with probability `∏_j (1 - p j)`.

## Main definitions

* `firstElem ω`: the least `i` with `ω i = true`, as `some i`, or `none` if there is none.

## Main results

* `randomSubsetLaw_real_firstElem`: the law of the least element of a random subset.
* `integral_comp_firstElem`: the expectation of a function of the least element.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory unitInterval Finset

namespace MathlibExt.Probability.Combinatorics.RandomSubset

variable {n : ℕ}

/-- **First element of a subset of `Fin n`.** For `ω : Fin n → Bool`, the indicator of the subset
`{i | ω i = true}` of $\{0, \dots, n - 1\}$, the least $i$ with `ω i = true`, as `some i`, and
`none` when there is no such $i$.

Source: introduced here. -/
def firstElem (ω : Fin n → Bool) : Option (Fin n) :=
  if h : ∃ i, ω i = true then some (Fin.find (fun i => ω i = true) h) else none

theorem firstElem_eq_some_iff {ω : Fin n → Bool} {i : Fin n} :
    firstElem ω = some i ↔ ω i = true ∧ ∀ j < i, ω j = false := by
  unfold firstElem
  split_ifs with h
  · rw [Option.some_inj, Fin.find_eq_iff]
    simp
  · exact ⟨fun h' => by simp at h', fun hi => absurd ⟨i, hi.1⟩ h⟩

theorem firstElem_eq_none_iff {ω : Fin n → Bool} : firstElem ω = none ↔ ∀ j, ω j = false := by
  unfold firstElem
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    refine ⟨fun h' => by simp at h', fun hall => ?_⟩
    simp [hall i] at hi
  · refine ⟨fun _ j => ?_, fun _ => rfl⟩
    simpa using fun hj => h ⟨j, hj⟩

-- The event that `i` is the least element is a box: no element before `i`, and `i` itself.
private lemma setOf_firstElem_eq_some (i : Fin n) :
    {ω : Fin n → Bool | firstElem ω = some i} =
      Set.univ.pi (fun j => if j < i then ({false} : Set Bool)
        else if j = i then ({true} : Set Bool) else Set.univ) := by
  ext ω
  simp only [Set.mem_ofPred_eq, firstElem_eq_some_iff, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨hi, hlt⟩ j
    split_ifs with h1 h2
    · simp [hlt j h1]
    · subst h2
      simp [hi]
    · trivial
  · intro h
    refine ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩

/-- **Law of the least element of a random subset.** Let a random subset $R$ of
$\{0, \dots, n - 1\}$ contain each $i$ independently with probability $p_i \in [0, 1]$. Then $i$ is
the least element of $R$ with probability $p_i \prod_{j < i} (1 - p_j)$, and $R$ is empty with
probability $\prod_j (1 - p_j)$.

Source: derived here. For $p_j = \mu l_j$, the first part is the probability, given by I. Jurić, S.
Aeschbacher and G. Coop, *The strength of selection against Neanderthal introgression*, PLoS
Genetics 12 (2016) e1006340, Methods ("Model"), that the $i$-th nearest exon of length $l_i$ holds
the nearest selected site. -/
theorem randomSubsetLaw_real_firstElem (p : Fin n → I) :
    (∀ i, (randomSubsetLaw p).real {ω | firstElem ω = some i} =
      (p i : ℝ) * ∏ j ∈ Iio i, (1 - (p j : ℝ))) ∧
    (randomSubsetLaw p).real {ω | firstElem ω = none} = ∏ j, (1 - (p j : ℝ)) := by
  classical
  refine ⟨fun i => ?_, ?_⟩
  · rw [setOf_firstElem_eq_some, measureReal_def, randomSubsetLaw, Measure.pi_pi,
      ENNReal.toReal_prod]
    have hterm : ∀ j, ((bernoulliMeasure true false (p j))
        (if j < i then ({false} : Set Bool) else if j = i then ({true} : Set Bool)
          else Set.univ)).toReal =
        (if j = i then (p i : ℝ) else 1) * (if j < i then 1 - (p j : ℝ) else 1) := by
      intro j
      rw [← measureReal_def]
      by_cases h1 : j < i
      · rw [ite_eq_left h1, ite_eq_right h1.ne, ite_eq_left h1, one_mul]
        exact bernoulliMeasure_real_apply_of_notMem_of_mem (p j) (measurableSet_singleton false)
          (by simp) rfl
      · by_cases h2 : j = i
        · subst h2
          rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h1, mul_one]
          exact bernoulliMeasure_real_apply_of_mem_of_notMem (p j) (measurableSet_singleton true)
            rfl (by simp)
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1, mul_one,
            probReal_univ]
    rw [prod_congr rfl fun j _ => hterm j, prod_mul_distrib, prod_ite_eq' univ i,
      ite_eq_left (mem_univ i), ← prod_filter, filter_gt_eq_Iio]
  · have hset : {ω : Fin n → Bool | firstElem ω = none} = avoidEvent univ := by
      ext ω
      simp [firstElem_eq_none_iff, avoidEvent]
    rw [hset, randomSubsetLaw_real_avoidEvent]

/-- **Expectation of a function of the least element of a random subset.** Let a random subset $R$
of $\{0, \dots, n - 1\}$ contain each $i$ independently with probability $p_i \in [0, 1]$, and let
$F$ be a real function of the least element of $R$, given as `F (some i)` when the least element is
$i$ and `F none` when $R$ is empty. Then
$\mathbb{E}[F] = \sum_i p_i \prod_{j < i} (1 - p_j)\,F(\mathrm{some}\ i) +
\prod_j (1 - p_j)\,F(\mathrm{none})$.

Source: derived here, from `randomSubsetLaw_real_firstElem`. -/
theorem integral_comp_firstElem (p : Fin n → I) (F : Option (Fin n) → ℝ) :
    ∫ ω, F (firstElem ω) ∂randomSubsetLaw p =
      ∑ i, (p i : ℝ) * (∏ j ∈ Iio i, (1 - (p j : ℝ))) * F (some i) +
        (∏ j, (1 - (p j : ℝ))) * F none := by
  classical
  obtain ⟨hsome, hnone⟩ := randomSubsetLaw_real_firstElem p
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  rw [← sum_fiberwise univ firstElem fun ω => (randomSubsetLaw p).real {ω} * F (firstElem ω)]
  have hfiber : ∀ o : Option (Fin n), ∑ ω ∈ univ with firstElem ω = o,
      (randomSubsetLaw p).real {ω} * F (firstElem ω) =
        (randomSubsetLaw p).real {ω | firstElem ω = o} * F o := by
    intro o
    rw [sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2], ← sum_mul,
      sum_measureReal_singleton]
    congr 2
    ext ω
    simp
  rw [sum_congr rfl fun o _ => hfiber o, Fintype.sum_option, hnone, add_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hsome i]

end MathlibExt.Probability.Combinatorics.RandomSubset
