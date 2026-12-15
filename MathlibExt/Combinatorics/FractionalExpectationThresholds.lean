/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.Combinatorics.FractionalExpectationThresholds`, submitted by David Ledvinka;
original statement from ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2021-194-2-FractionalExpectationThresholds.lean.
The following notice applies to the adapted portions:
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka

The definitions `IsWeaklySmall`, `p_c`, `q_f` and `l` and the statement of `theorem_1_1` have
been moved here from `WantedExt.Combinatorics.FractionalExpectationThresholdsWanted`; the
benchmark's single constant is expressed by the existential statement of `theorem_1_1`. The
choice of constant, the reduction from the integral estimate and the proofs are new. lean-eval
ships no NOTICE file.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.SetBernoulli
public import MathlibExt.Combinatorics.SetFamily.KahnKalai.Threshold

/-!
# A constant for fractional expectation-thresholds

Frankston, Kahn, Narayanan and Park, *Thresholds versus fractional expectation-thresholds*,
Theorem 1.1 (https://arxiv.org/abs/1910.13433v2, p. 1), assert existence of a universal
constant, not a particular numerical value. Here `threshold_le_of_integral_bound` assumes
the **integral** estimate of
B. Park and J. Vondrák, *A simple proof of the non-uniform Kahn–Kalai conjecture*,
§2.3, pp. 5–6 (https://arxiv.org/abs/2306.12576v1), and derives the fractional estimate with
coefficient `12 / Real.log 2`. The integral estimate is
`KahnKalai.threshold_le_six_mul_expectationThreshold`, so `p_c_le_K_mul_q_f_mul_log` proves the
fractional estimate with this coefficient and `theorem_1_1` the existence of a constant.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.FractionalExpectationThresholdsWanted
namespace FractionalExpectationThresholds

open ProbabilityTheory unitInterval Set
open scoped NNReal

open Classical in
/-- **Weakly $p$-small families.** Let $X$ be a finite set, $p \in [0, 1]$, and $\mathcal F$ a
family of subsets of $X$. Then $\mathcal F$ is weakly $p$-small if there is a function $g$ from
subsets of $X$ to the nonnegative reals such that $\sum_{S \subseteq T} g(S) \ge 1$ for every
$T \in \mathcal F$ and $\sum_{S \subseteq X} g(S)\, p^{|S|} \le 1/2$. -/
def IsWeaklySmall {X : Type*} [Fintype X] (p : I) (𝓕 : Set (Set X)) : Prop :=
  ∃ g : Set X → ℝ≥0, (∀ T ∈ 𝓕, ∑ S with S ⊆ T, g S ≥ 1) ∧ ∑ S, g S * (p : ℝ) ^ S.ncard ≤ 2⁻¹

open Classical in
/-- **The threshold $p_c(\mathcal F)$.** For a set $X$ and $p \in [0, 1]$, let $\mu_p$ be the
$p$-biased product measure on subsets of $X$, under which each element of $X$ lies in the
random subset independently with probability $p$. For a family $\mathcal F$ of subsets of $X$,
$p_c(\mathcal F)$ is some $p \in [0, 1]$ with $\mu_p(\mathcal F) = 1/2$ if such a $p$ exists,
and $0$ otherwise.

When $X$ is finite and $\mathcal F$ is increasing, nonempty and not the family of all subsets
of $X$, such a $p$ exists and is unique; it is the threshold of $\mathcal F$. -/
noncomputable def p_c {X : Type*} (𝓕 : Set (Set X)) : I :=
  if h : ∃ p, setBer(univ, p).real (𝓕 : Set (Set X)) = 2⁻¹ then Classical.choose h else 0

/-- **The fractional expectation-threshold $q_f(\mathcal F)$.** For a family $\mathcal F$ of
subsets of a finite set $X$, $q_f(\mathcal F)$ is the supremum, in $[0, 1]$, of the set of all
$p \in [0, 1]$ such that $\mathcal F$ is weakly $p$-small; it is $0$ if there is no such $p$. -/
noncomputable def q_f {X : Type*} [Fintype X] (𝓕 : Set (Set X)) : I :=
  sSup {p | IsWeaklySmall p 𝓕}

/-- **Size of a largest minimal element, $\ell(\mathcal F)$.** For a family $\mathcal F$ of
subsets of a set $X$, $\ell(\mathcal F)$ is the largest cardinality of a minimal element of
$\mathcal F$ (minimal with respect to inclusion), a natural number.

By convention $\ell(\mathcal F) = 0$ when $\mathcal F$ has no minimal element or when the
cardinalities of its minimal elements are unbounded, and an infinite set counts as having
cardinality $0$. -/
noncomputable def l {X : Type*} (𝓕 : Set (Set X)) : ℕ :=
  ⨆ (A : 𝓕) (_ : IsMin A), (A : Set X).ncard

/-- **The coefficient $K = 12/\ln 2$.** The real number $K = 12/\ln 2$, where $\ln$ is the natural
logarithm.

Source: B. Park and J. Vondrák, *A simple proof of the non-uniform Kahn–Kalai conjecture*,
[arXiv:2306.12576v1](https://arxiv.org/pdf/2306.12576v1), §2.3, pp. 5–6. The paper gives the
integral estimate with $L=6$; the coefficient $12/\ln 2$ is chosen for the reduction here. -/
noncomputable def K : ℝ := 12 / Real.log 2

/-- **The integral expectation-threshold $q_c(\mathcal F)$.** Let $\mathcal F$ be a family of
subsets of a finite set $X$. A family $G$ of subsets of $X$ covers $\mathcal F$ if every member of
$\mathcal F$ contains a member of $G$. Then $q_c(\mathcal F)$ is the supremum in $[0,1]$ of the
parameters $q\in(0,1)$ for which some cover $G$ has cost $\sum_{S\in G} q^{|S|}\le 1/2$, and it
is $0$ if there is no such parameter.

Source: B. Park and J. Vondrák, *A simple proof of the non-uniform Kahn–Kalai conjecture*,
[arXiv:2306.12576v1](https://arxiv.org/pdf/2306.12576v1), §1, Definitions 2–3 and the uniform
threshold on p. 1. The source takes a finite ground set and a nontrivial increasing family.
Finiteness is retained for that setting; the definition extends to all families. -/
noncomputable def q_c {X : Type*} [_instX : Fintype X] (𝓕 : Set (Set X)) : I :=
  sSup {p | p ∈ Ioo (0 : I) 1 ∧ ∃ G : Finset (Set X),
    (∀ T ∈ 𝓕, ∃ S ∈ G, S ⊆ T) ∧ ∑ S ∈ G, (p : ℝ) ^ S.ncard ≤ 2⁻¹}

/-- **The integral expectation-threshold is at most the fractional one.** For every family
$\mathcal F$ of subsets of a finite set, $q_c(\mathcal F)\le q_f(\mathcal F)$.

Source: K. Frankston, J. Kahn, B. Narayanan and J. Park, *Thresholds versus fractional
expectation-thresholds*, [arXiv:1910.13433v2](https://arxiv.org/pdf/1910.13433v2), §1, (3), p. 2.
The first inequality is stated for nontrivial increasing families; the extension here is to all
families. -/
theorem q_c_le_q_f {X : Type*} [Fintype X] (𝓕 : Set (Set X)) : q_c 𝓕 ≤ q_f 𝓕 := by
  classical
  apply sSup_le_sSup
  rintro p ⟨_, G, hG, hcost⟩
  refine ⟨fun S => if S ∈ G then 1 else 0, ?_, ?_⟩
  · intro T hT
    obtain ⟨S, hS, hST⟩ := hG T hT
    exact (show 1 ≤ (if S ∈ G then 1 else 0 : ℝ≥0) by simp [hS]).trans
      (Finset.single_le_sum (f := fun A => if A ∈ G then (1 : ℝ≥0) else 0)
        (fun _ _ => zero_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hST⟩))
  · simpa [apply_ite, ite_mul, Finset.sum_ite_mem] using hcost

private theorem six_mul_logb_le {r : ℕ} (hr : 2 ≤ r) :
    6 * Real.logb 2 (2 * (r : ℝ)) ≤ K * Real.log r := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hr'
  rw [K, Real.logb, Real.log_mul (by norm_num) (by positivity)]
  field_simp [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  linarith

/-- **Reduction from the uniform integral bound.** Let $X$ be a finite set. Suppose that for every
integer $r\ge1$ and every nonempty family $H$ of subsets of $X$ whose members have at most $r$
elements, with $\varnothing\notin H$, the supremum in $[0,1]$ of the $p\in(0,1)$ with
$\mu_p(\langle H\rangle)\le 1/2$ is at most $6q_c(\langle H\rangle)\log_2(2r)$, where $\mu_p$ is the
$p$-biased product measure and $\langle H\rangle$ the upward closure of $H$. Then every increasing
family $\mathcal F$ of subsets of $X$ with $\ell(\mathcal F)\ge2$ satisfies
$p_c(\mathcal F)\le K q_f(\mathcal F)\ln\ell(\mathcal F)$, where $K=12/\ln 2$.

Source: B. Park and J. Vondrák, *A simple proof of the non-uniform Kahn–Kalai conjecture*,
[arXiv:2306.12576v1](https://arxiv.org/pdf/2306.12576v1), §2.3, pp. 5–6; footnote 1 on p. 1
fixes the logarithm to base two. The source gives the assumed integral estimate with $L=6$,
not the conditional reduction to the fractional bound. -/
theorem threshold_le_of_integral_bound {X : Type*} [Fintype X]
    (hPV : ∀ (H : Set (Set X)) (r : ℕ), H.Nonempty → ∅ ∉ H → 1 ≤ r →
      (∀ S ∈ H, S.ncard ≤ r) →
      ((sSup {p : I | p ∈ Ioo 0 1 ∧
        setBer(univ, p).real (upperClosure H : Set (Set X)) ≤ 2⁻¹} : I) : ℝ) ≤
        6 * q_c (upperClosure H : Set (Set X)) * Real.logb 2 (2 * (r : ℝ)))
    (𝓕 : Set (Set X)) (h𝓕 : IsUpperSet 𝓕) (hl : 2 ≤ l 𝓕) :
    (p_c 𝓕 : ℝ) ≤ K * q_f 𝓕 * Real.log (l 𝓕) := by
  classical
  let H : Set (Set X) := Subtype.val '' {A : 𝓕 | IsMin A}
  obtain ⟨A, hm, hsize⟩ : ∃ A : 𝓕, IsMin A ∧ 2 ≤ A.val.ncard := by
    by_contra! h
    have : l 𝓕 ≤ 1 := ciSup_le' fun A => ciSup_le' fun hm => Nat.le_of_lt_succ (h A hm)
    omega
  have hH : H.Nonempty := ⟨_, A, hm, rfl⟩
  have hmin : ∅ ∉ H := by
    rintro ⟨B, _, hb⟩
    have hBA : B ≤ A := show B.val ⊆ A.val by simp [hb]
    have hAB : A = B := le_antisymm (hm hBA) hBA
    simp [hAB, hb] at hsize
  have hbounded : ∀ S ∈ H, Set.ncard S ≤ l 𝓕 := by
    rintro _ ⟨A, hA, rfl⟩
    exact (le_ciSup_of_le (Set.finite_range _).bddAbove A <|
      le_ciSup_of_le (Set.finite_range _).bddAbove hA le_rfl)
  have hgen : (upperClosure H : Set (Set X)) = 𝓕 := by
    ext T
    constructor
    · rintro ⟨_, ⟨A, _, rfl⟩, hAT⟩
      exact h𝓕 hAT A.property
    · intro hT
      obtain ⟨B, hBT, hB, hminB⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ 𝓕) T hT
      exact ⟨B, ⟨⟨B, hB⟩, fun C hCB => hminB C.property hCB, rfl⟩, hBT⟩
  have hbound := hPV H (l 𝓕) hH hmin (by omega) hbounded
  rw [hgen] at hbound
  have h1 : (p_c 𝓕 : ℝ) ≤
      ((sSup {p : I | p ∈ Ioo 0 1 ∧ setBer(univ, p).real 𝓕 ≤ 2⁻¹} : I) : ℝ) := by
    change p_c 𝓕 ≤ _
    unfold p_c
    split_ifs with hex
    · let p := Classical.choose hex
      have hp : setBer(univ, p).real 𝓕 = 2⁻¹ := Classical.choose_spec hex
      change p ≤ _
      rcases eq_or_lt_of_le (bot_le : (0 : I) ≤ p) with h0 | h0
      · rw [← h0]
        exact bot_le
      have hp1 : p < 1 := by
        apply lt_of_le_of_ne (le_top : p ≤ (1 : I))
        intro heq
        rw [heq] at hp
        change setBer(univ, (1 : I)).real 𝓕 = 2⁻¹ at hp
        rw [setBernoulli_one, MeasureTheory.Measure.dirac_real_apply_of_mem
          (h𝓕 (subset_univ _) A.property)] at hp
        norm_num at hp
      exact le_sSup ⟨⟨h0, hp1⟩, hp.le⟩
    · exact bot_le
  have hq : (q_c 𝓕 : ℝ) ≤ q_f 𝓕 := q_c_le_q_f 𝓕
  have log_nonneg : 0 ≤ Real.log (l 𝓕) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ l 𝓕 by omega))
  calc
    (p_c 𝓕 : ℝ) ≤ _ := h1.trans hbound
    _ = q_c 𝓕 * (6 * Real.logb 2 (2 * (l 𝓕 : ℝ))) := by ring
    _ ≤ q_c 𝓕 * (K * Real.log (l 𝓕)) := mul_le_mul_of_nonneg_left (six_mul_logb_le hl) (q_c 𝓕).2.1
    _ ≤ q_f 𝓕 * (K * Real.log (l 𝓕)) := mul_le_mul_of_nonneg_right hq
      (mul_nonneg (by unfold K; positivity) log_nonneg)
    _ = _ := by ring

/-- **Thresholds versus fractional expectation-thresholds, with the constant $K = 12/\ln 2$.**
For every finite type $X$ and every increasing family $\mathcal F$ of subsets of $X$ whose
largest inclusion-minimal member has size $\ell(\mathcal F)\ge 2$,
$$p_c(\mathcal F) \le K\,q_f(\mathcal F)\ln\ell(\mathcal F), \qquad K = 12/\ln 2,$$
where $p_c$ is the threshold, $q_f$ the fractional expectation-threshold and $\ln$ the natural
logarithm.

Source: K. Frankston, J. Kahn, B. Narayanan and J. Park, *Thresholds versus fractional
expectation-thresholds*, [arXiv:1910.13433v2](https://arxiv.org/pdf/1910.13433v2), §1,
Theorem 1.1, p. 1, for the form of the bound, with an unspecified constant and for every
increasing family. The constant $12/\ln 2$ and the passage from the integral estimate of
B. Park and J. Vondrák, *A simple proof of the non-uniform Kahn–Kalai conjecture*,
[arXiv:2306.12576v1](https://arxiv.org/pdf/2306.12576v1), §2.3, pp. 5–6 ($L = 6$), to $q_f$ are
derived here, through the reduction from the integral bound proved in this module. -/
theorem p_c_le_K_mul_q_f_mul_log {X : Type*} [Fintype X] (𝓕 : Set (Set X)) (h𝓕 : IsUpperSet 𝓕)
    (hl : 2 ≤ l 𝓕) : (p_c 𝓕 : ℝ) ≤ K * q_f 𝓕 * Real.log (l 𝓕) :=
  threshold_le_of_integral_bound
    (fun H _ _ _ hr hH => KahnKalai.threshold_le_six_mul_expectationThreshold H hr hH) 𝓕 h𝓕 hl

universe u

/-- **Thresholds versus fractional expectation-thresholds.** There is a real constant $C$ such that,
for every finite set $X$ and every increasing family $\mathcal F$ of subsets of $X$ whose largest
inclusion-minimal member has size $\ell(\mathcal F)\ge 2$,
$$p_c(\mathcal F) \le C\,q_f(\mathcal F)\ln\ell(\mathcal F),$$
where $p_c$ is the threshold, $q_f$ the fractional expectation-threshold and $\ln$ the natural
logarithm. One such constant is $K = 12/\ln 2$, as proved in this module.

Source: K. Frankston, J. Kahn, B. Narayanan and J. Park, *Thresholds versus fractional
expectation-thresholds*, [arXiv:1910.13433v2](https://arxiv.org/pdf/1910.13433v2), §1, Theorem 1.1,
p. 1. The source states the bound for every increasing family; this statement uses the restriction
$\ell(\mathcal F)\ge 2$. -/
theorem theorem_1_1 : ∃ C : ℝ, ∀ (X : Type u) [Fintype X] (𝓕 : Set (Set X)),
    IsUpperSet 𝓕 → 2 ≤ l 𝓕 → (p_c 𝓕 : ℝ) ≤ C * q_f 𝓕 * Real.log (l 𝓕) :=
  ⟨K, fun _ _ 𝓕 h𝓕 hl => p_c_le_K_mul_q_f_mul_log 𝓕 h𝓕 hl⟩

end FractionalExpectationThresholds
end MathlibExt.Combinatorics.FractionalExpectationThresholdsWanted
