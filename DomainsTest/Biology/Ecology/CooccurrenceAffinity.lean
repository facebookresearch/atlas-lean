/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.CooccurrenceAffinity
import Mathlib.Tactic.NormNum

/-! # Tests for the log-odds affinity under the extended hypergeometric model

* On $4$ sites with $m_A = m_B = 2$, at zero affinity the probability that the two species share
  exactly one site is $2/3$.
* On $2$ sites with one site for each species and $p_1 = p_2 = 1/2$, the urn gives the two species
  the same site with conditional probability $1/2$.
* On $4$ sites with $m_A = m_B = 2$, the parameters under which $1$ is a median of the number of
  shared sites form a closed interval with a nonempty interior, and the test-inverted confidence
  sets of level $1/10$ cover every parameter with probability at least $9/10$.
-/

public section

namespace DomainsTest.Biology.Ecology.CooccurrenceAffinity

open Domains.Biology.Ecology.CooccurrenceAffinity Finset Real

/-- On $4$ sites with $m_A = m_B = 2$, the extended hypergeometric probability of $1$ at zero
affinity is $\binom{2}{1}\binom{2}{1}/\binom{4}{2} = 2/3$. -/
theorem extHypergeom_four_two_two_one : extHypergeom 4 2 2 0 1 = 2 / 3 := by
  rw [extHypergeom_zero (by norm_num) (by norm_num),
    ProbabilityTheory.hypergeometricReal_of_le (by norm_num)]
  norm_num [Nat.choose]

/-- On $2$ sites, with species $A$ on one uniformly random site and species $B$ on each site with
probability $1/2$, the conditional probability that the two species share a site, given that $B$
occupies one site, is $1/2$. -/
theorem urn_two_sites :
    urnProb 2 1 (1 / 2) (1 / 2) (fun A B => (A ∩ B).card = 1 ∧ B.card = 1) /
      urnProb 2 1 (1 / 2) (1 / 2) (fun _ B => B.card = 1) = 1 / 2 := by
  rw [(urn_conditional_law (N := 2) (mA := 1) (mB := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2.1 1]
  have h : log ((1 / 2 : ℝ) * (1 - 1 / 2) / (1 / 2 * (1 - 1 / 2))) = 0 := by norm_num
  rw [h, extHypergeom_zero (by norm_num) (by norm_num),
    ProbabilityTheory.hypergeometricReal_of_le (by norm_num)]
  norm_num [Nat.choose]

/-- On $4$ sites with $m_A = m_B = 2$, the set of the parameters $a$ under which $1$ is a median of
the number of shared sites, $P_a(X \le 1) \ge 1/2$ and $P_a(X \ge 1) \ge 1/2$, is a closed interval
$[a_-, a_+]$ with $a_- < a_+$. -/
theorem median_four_two_two : ∃ a b : ℝ, a < b ∧
    {α | 1 / 2 ≤ ∑ k ∈ range 2, extHypergeom 4 2 2 α k ∧
      1 / 2 ≤ ∑ k ∈ Icc 1 2, extHypergeom 4 2 2 α k} = Set.Icc a b := by
  obtain ⟨a, b, hab, -, -, -, -, -, hset, -⟩ :=
    median_set_eq_Icc (N := 4) (mA := 2) (mB := 2) (x := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact ⟨a, b, hab, hset⟩

/-- On $4$ sites with $m_A = m_B = 2$, the test-inverted confidence sets of level $1/10$ cover every
parameter with probability at least $9/10$. -/
theorem coverage_four_two_two (α : ℝ) :
    9 / 10 ≤ ∑ x ∈ (Icc 0 2).filter (fun x =>
      1 / 10 / 2 < ∑ k ∈ range (x + 1), extHypergeom 4 2 2 α k ∧
        1 / 10 / 2 < ∑ k ∈ Icc x 2, extHypergeom 4 2 2 α k), extHypergeom 4 2 2 α x := by
  have := (testInverted_interval (N := 4) (mA := 2) (mB := 2) (γ := 1 / 10) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2 α
  have h1 : (2 + 2 - 4 : ℕ) = 0 := by norm_num
  have h2 : min 2 2 = 2 := by norm_num
  rw [h1, h2] at this
  norm_num at this ⊢
  exact this

end DomainsTest.Biology.Ecology.CooccurrenceAffinity
