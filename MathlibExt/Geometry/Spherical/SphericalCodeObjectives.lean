/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ComparatorChallenges/B_SphericalCodes.lean` (OpenAI, `openai/ten-proofs` at
`94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`):
Copyright (c) OpenAI. Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
Adapted portions: the interlacing predicate, objective formulas, and feasible objective sets.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith

/-!
# Interlacing and spherical-code objectives

For arrays with $a_0>b_0>a_1>\cdots>b_{r-1}>a_r\ge 0$, the Lagrange weights in the coordinate
$q(u)=u(1+u)$ are positive and sum to one. The entropy objective is nonnegative, and for every
real cutoff $s<1$ there is a strictly feasible array at each level, including level zero.

## References

* OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, §1.2,
  pp. 30–31 (equation (9) and the formulas preceding Theorem 1.2), and §7, p. 59, equation (83).
  <https://cdn.openai.com/pdf/ten-proofs-oai.pdf>
* OpenAI, `ten-proofs`, `ComparatorChallenges/B_SphericalCodes.lean`, `sphericalEntropy`
  (lines 28–29) and `HigherHierarchy` (lines 190–237 and 246–250).
  <https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L190-L250>
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Geometry.SphericalCodeHierarchy

variable {r : ℕ} {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}

local notation "q" => fun (u : ℝ) ↦ u * (1 + u)
local notation "hS" => fun u : ℝ ↦ (1 + u) * Real.logb 2 (1 + u) - u * Real.logb 2 u
local notation "atom" => fun u : ℝ ↦ Real.sqrt (q u) / (1 + 2 * u)

/-- **Strict interlacing.** At level $r$, $a_r\ge 0$ and $a_i>b_i>a_{i+1}$ for every $i<r$.
At level zero the only condition is $a_0\ge 0$. -/
def Interlacing (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : Prop :=
  0 ≤ a (Fin.last r) ∧ ∀ i, b i < a i.castSucc ∧ a i.succ < b i

/-- **Lagrange weight of a spherical-code objective.** At index $\ell\le r$ divide the
product of $q(a_\ell)-q(b_j)$ over $j<r$ by the product of $q(a_\ell)-q(a_j)$ over
$j\le r$ with $j\ne\ell$, where $q(u)=u(1+u)$. Empty products are one, and on arbitrary
arrays a zero denominator gives zero by real division. -/
noncomputable def lagrangeWeight (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) (ℓ : Fin (r + 1)) : ℝ :=
  (∏ j, (q (a ℓ) - q (b j))) / ∏ j : Fin r, (q (a ℓ) - q (a (ℓ.succAbove j)))

/-- **Spectral objective.** For arrays of lengths $r+1$ and $r$, $\Gamma(a,b)$ is the sum
of $w_\ell\sqrt{a_\ell(1+a_\ell)}/(1+2a_\ell)$ over $\ell\le r$, with Lagrange weights
$w_\ell$. The formula uses the total real square root and division: the square root of
a negative input and division by zero both give zero. -/
noncomputable def gamma (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : ℝ :=
  ∑ ℓ, lagrangeWeight a b ℓ * atom (a ℓ)

/-- **Entropy objective.** For arrays of lengths $r+1$ and $r$, $\Phi(a,b)$ is the sum
of $h_S$ on $a$ minus its sum on $b$, where $h_S(u)=(1+u)\log_2(1+u)-u\log_2(u)$.
An empty sum is zero and the logarithmic product at zero is zero. On negative arguments
Lean's real logarithm uses the absolute value. -/
noncomputable def phi (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ) : ℝ :=
  (∑ i, hS (a i)) - ∑ i, hS (b i)

/-- **Strict feasible objectives at a fixed level.** The values of $\Phi(a,b)$ for strictly
interlacing arrays at level $r$ with $s<2\Gamma(a,b)$. -/
def levelObjectives (r : ℕ) (s : ℝ) : Set ℝ :=
  {z | ∃ (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ), Interlacing a b ∧ s < 2 * gamma a b ∧ phi a b = z}

/-- **Weakly feasible objectives across all levels.** The values of $\Phi(a,b)$ for strictly
interlacing arrays at any natural-number level with $s\le 2\Gamma(a,b)$. -/
def closedObjectives (s : ℝ) : Set ℝ :=
  {z | ∃ (r : ℕ) (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ),
    Interlacing a b ∧ s ≤ 2 * gamma a b ∧ phi a b = z}

/-- **Interlacing from adjacent inequalities.** A nonnegative last entry and the two strict
inequalities in each adjacent pair give strict interlacing. -/
lemma Interlacing.of_adjacent (hlast : 0 ≤ a (Fin.last r))
    (hab : ∀ i, b i < a i.castSucc) (hba : ∀ i, a i.succ < b i) : Interlacing a b :=
  ⟨hlast, fun i ↦ ⟨hab i, hba i⟩⟩

/-- **An inner entry lies strictly between its neighbors.** For strictly interlacing arrays,
$b_i$ lies in the open interval $(a_{i+1},a_i)$ at each inner index $i<r$. -/
lemma Interlacing.between (h : Interlacing a b) (i : Fin r) :
    b i ∈ Set.Ioo (a i.succ) (a i.castSucc) :=
  ⟨(h.2 i).2, (h.2 i).1⟩

/-- **The outer entries decrease strictly.** The $a$ array of a strictly interlacing pair
is strictly decreasing in its index. -/
lemma Interlacing.strictAnti (h : Interlacing a b) : StrictAnti a := by
  apply Fin.strictAnti_iff_succ_lt.mpr
  exact fun i ↦ (h.2 i).2.trans (h.2 i).1

/-- **The outer entries are nonnegative.** Every $a_i$ of a strictly interlacing pair
is at least its nonnegative last entry. -/
lemma Interlacing.nonneg (h : Interlacing a b) (i : Fin (r + 1)) : 0 ≤ a i :=
  h.1.trans (h.strictAnti.antitone (Fin.le_last i))

private lemma quadratic_strictMonoOn : StrictMonoOn q (Set.Ici 0) := by
  intro x hx y _ hxy
  have hx' : 0 ≤ x := hx
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hxy (by linarith) (by positivity) (by linarith)

/-- **Distinct transformed outer coordinates.** For strictly interlacing arrays the
$q(a_i)=a_i(1+a_i)$ decrease strictly, so in particular they are pairwise distinct. -/
lemma Interlacing.strictAnti_quadratic (h : Interlacing a b) : StrictAnti (fun i ↦ q (a i)) :=
  fun i j hij ↦ quadratic_strictMonoOn (h.nonneg j) (h.nonneg i) (h.strictAnti hij)

/-- **Nonzero weight denominator.** For strictly interlacing arrays the product of differences
with all other transformed outer coordinates is nonzero at every outer index. -/
lemma Interlacing.weight_denominator_ne_zero (h : Interlacing a b) (i : Fin (r + 1)) :
    (∏ j ∈ Finset.univ.erase i, (q (a i) - q (a j))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr ?_
  exact fun heq ↦ (Finset.mem_erase.mp hj).1 (h.strictAnti_quadratic.injective heq.symm)

/-- **Weight formula over the erased index set.** For any arrays, the denominator of the
Lagrange weight at $i$ can be taken over the outer index set with $i$ erased. -/
lemma lagrangeWeight_eq_prod_erase (i : Fin (r + 1)) :
    lagrangeWeight a b i = (∏ j, (q (a i) - q (b j))) /
      ∏ j ∈ Finset.univ.erase i, (q (a i) - q (a j)) := by
  have hs : (Finset.univ : Finset (Fin (r + 1))).erase i =
      (Finset.univ : Finset (Fin r)).map i.succAboveEmb := by
    conv_lhs => rw [Fin.univ_succAbove r i]
    rw [Finset.erase_cons]
  rw [lagrangeWeight, hs, Finset.prod_map]
  rfl

/-- **Positive weights.** Every Lagrange weight of strictly interlacing arrays is positive. -/
lemma Interlacing.lagrangeWeight_pos (h : Interlacing a b) (ℓ : Fin (r + 1)) :
    0 < lagrangeWeight a b ℓ := by
  rw [lagrangeWeight, ← Finset.prod_div_distrib]
  refine Finset.prod_pos fun j _ ↦ ?_
  have hb : 0 ≤ b j := (h.nonneg j.succ).trans (h.2 j).2.le
  by_cases hj : j.castSucc < ℓ
  · rw [Fin.succAbove_of_castSucc_lt _ _ hj]
    apply div_pos_of_neg_of_neg
    · exact sub_neg.mpr (quadratic_strictMonoOn (h.nonneg ℓ) hb
        ((h.strictAnti.antitone (Fin.castSucc_lt_iff_succ_le.mp hj)).trans_lt (h.2 j).2))
    · exact sub_neg.mpr (h.strictAnti_quadratic hj)
  · have hj' : ℓ ≤ j.castSucc := le_of_not_gt hj
    rw [Fin.succAbove_of_le_castSucc _ _ hj']
    apply div_pos
    · exact sub_pos.mpr (quadratic_strictMonoOn hb (h.nonneg ℓ)
        ((h.2 j).1.trans_le (h.strictAnti.antitone hj')))
    · exact sub_pos.mpr (h.strictAnti_quadratic (hj'.trans_lt Fin.castSucc_lt_succ))

/-- **Weights sum to one.** For strictly interlacing arrays, including level zero, the Lagrange
weights sum to one. This is the highest coefficient in the Lagrange interpolation formula. -/
lemma Interlacing.sum_lagrangeWeight (h : Interlacing a b) : ∑ i, lagrangeWeight a b i = 1 := by
  classical
  open Polynomial in
  let P : Polynomial ℝ := ∏ j : Fin r, (X - C (q (b j)))
  have hP : P.Monic := Polynomial.monic_prod_X_sub_C _ _
  have hdeg : P.degree = (r : WithBot ℕ) := by
    dsimp only [P]
    rw [Polynomial.degree_prod]
    simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_one]
  have hcoeff := Lagrange.leadingCoeff_eq_sum (s := Finset.univ)
    (v := fun i ↦ q (a i)) h.strictAnti_quadratic.injective.injOn (P := P) (by simp [hdeg])
  rw [hP.leadingCoeff] at hcoeff
  simpa [lagrangeWeight_eq_prod_erase, P, Polynomial.eval_prod] using hcoeff.symm

/-- **Rescaled spectral objective.** Twice the spectral objective is the weighted sum
of the terms $2\sqrt{a_\ell(1+a_\ell)}/(1+2a_\ell)$. -/
lemma two_mul_gamma_eq_sum :
    2 * gamma a b = ∑ ℓ, lagrangeWeight a b ℓ * (2 * Real.sqrt (q (a ℓ)) / (1 + 2 * a ℓ)) := by
  rw [gamma, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Paired entropy differences.** For any arrays, the entropy objective is the entropy of
$a_r$ plus the sum of the differences $h_S(a_i)-h_S(b_i)$ over $i<r$. -/
lemma phi_eq_sum_differences :
    phi a b = hS (a (Fin.last r)) + ∑ i, (hS (a i.castSucc) - hS (b i)) := by
  rw [phi, Fin.sum_univ_castSucc, Finset.sum_sub_distrib
    (f := fun i : Fin r ↦ hS (a i.castSucc)) (g := fun i : Fin r ↦ hS (b i))]
  abel

private lemma entropy_strictMonoOn : StrictMonoOn hS (Set.Ici 0) := by
  let f : ℝ → ℝ := fun u ↦ ((1 + u) * Real.log (1 + u) - u * Real.log u) / Real.log 2
  have hf : hS = f := by
    funext u
    dsimp only [f, Real.logb]
    ring
  rw [hf]
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact (((Real.continuous_mul_log.comp (continuous_const.add continuous_id)).sub
      Real.continuous_mul_log).div_const _).continuousOn
  · intro u hu
    have hu' : 0 < u := by simpa using hu
    have h1u : 0 < 1 + u := by positivity
    have hd := (((Real.hasDerivAt_mul_log h1u.ne').comp u ((hasDerivAt_id u).const_add 1)).sub
      (Real.hasDerivAt_mul_log hu'.ne')).div_const (Real.log 2)
    change HasDerivAt f _ u at hd
    rw [hd.deriv, mul_one, add_sub_add_right_eq_sub]
    exact div_pos (sub_pos.mpr (Real.log_lt_log hu' (by linarith))) (Real.log_pos (by norm_num))

/-- **Nonnegative entropy objective.** For strictly interlacing arrays, the unpaired entropy
and each paired entropy difference are nonnegative, so $0\le\Phi(a,b)$. -/
lemma Interlacing.phi_nonneg (h : Interlacing a b) : 0 ≤ phi a b := by
  rw [phi_eq_sum_differences]
  refine add_nonneg ?_ (Finset.sum_nonneg fun i _ ↦ ?_)
  · simpa using entropy_strictMonoOn.monotoneOn (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
      (h.nonneg (Fin.last r)) (h.nonneg (Fin.last r))
  · exact sub_nonneg.mpr (entropy_strictMonoOn.monotoneOn
      ((h.nonneg i.succ).trans (h.2 i).2.le) (h.nonneg i.castSucc) (h.2 i).1.le)

/-- **Fixed-level feasible values.** A real value is a strict feasible objective at level $r$
exactly when some strictly interlacing arrays at that level attain it and satisfy $s<2\Gamma$. -/
lemma mem_levelObjectives_iff {s z : ℝ} : z ∈ levelObjectives r s ↔
    ∃ (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ), Interlacing a b ∧ s < 2 * gamma a b ∧ z = phi a b := by
  simp only [levelObjectives, Set.mem_ofPred_eq, eq_comm (a := z)]

/-- **Weak hierarchy feasible values.** A real value is a weakly feasible hierarchy objective
exactly when strictly interlacing arrays at some level attain it and satisfy $s\le 2\Gamma$. -/
lemma mem_closedObjectives_iff {s z : ℝ} : z ∈ closedObjectives s ↔
    ∃ (r : ℕ) (a : Fin (r + 1) → ℝ) (b : Fin r → ℝ),
      Interlacing a b ∧ s ≤ 2 * gamma a b ∧ z = phi a b := by
  simp only [closedObjectives, Set.mem_ofPred_eq, eq_comm (a := z)]

/-- **Zero bounds the level objective set below.** Every strict feasible objective value
at level $r$ is nonnegative, for any real cutoff $s$. -/
lemma zero_mem_lowerBounds_levelObjectives (r : ℕ) (s : ℝ) :
    0 ∈ lowerBounds (levelObjectives r s) := by
  rintro _ ⟨a, b, hi, _, rfl⟩
  exact hi.phi_nonneg

/-- **Zero bounds the closed objective set below.** Every weakly feasible hierarchy
objective value is nonnegative, for any real cutoff $s$. -/
lemma zero_mem_lowerBounds_closedObjectives (s : ℝ) : 0 ∈ lowerBounds (closedObjectives s) := by
  rintro _ ⟨r, a, b, hi, _, rfl⟩
  exact hi.phi_nonneg

/-- **Every level is feasible below one.** For any real $s<1$ and every level $r$, there
exist strictly interlacing arrays with $s<2\Gamma$. -/
lemma levelObjectives_nonempty (r : ℕ) {s : ℝ} (hs : s < 1) : (levelObjectives r s).Nonempty := by
  let c : ℝ := 1 / (1 - s)
  have hpos : 0 < 1 - s := sub_pos.mpr hs
  let a : Fin (r + 1) → ℝ := fun i ↦ c + 2 * ((r : ℝ) - (i : ℕ))
  let b : Fin r → ℝ := fun i ↦ a i.castSucc - 1
  have ha (i : Fin (r + 1)) : c ≤ a i := by
    have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    dsimp [a]
    linarith
  have hc : 0 ≤ c := by positivity
  have hi : Interlacing a b := by
    refine Interlacing.of_adjacent (hc.trans (ha _)) (fun i ↦ sub_lt_self _ zero_lt_one) ?_
    intro i
    simp only [a, b, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    linarith
  refine ⟨phi a b, a, b, hi, ?_, rfl⟩
  have hatom (i : Fin (r + 1)) : s < 2 * Real.sqrt (q (a i)) / (1 + 2 * a i) := by
    have hai := hi.nonneg i
    have hmul : 1 ≤ a i * (1 - s) := (div_le_iff₀ hpos).mp (ha i)
    have hsqrt : a i ≤ Real.sqrt (q (a i)) := by
      apply (Real.le_sqrt hai (by positivity)).mpr
      dsimp only
      nlinarith only [hai]
    apply (lt_div_iff₀ (by positivity)).mpr
    calc
      s * (1 + 2 * a i) < 2 * a i := by linarith only [hs, hmul]
      _ ≤ 2 * Real.sqrt (q (a i)) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
  rw [two_mul_gamma_eq_sum]
  calc
    s = ∑ i, lagrangeWeight a b i * s := by simp [← Finset.sum_mul, hi.sum_lagrangeWeight]
    _ < _ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
      mul_lt_mul_of_pos_left (hatom i) (hi.lagrangeWeight_pos i)

/-- **The closed hierarchy is feasible below one.** For every real $s<1$ its objective set is
nonempty; a strict level-zero witness is also weakly feasible. -/
lemma closedObjectives_nonempty {s : ℝ} (hs : s < 1) : (closedObjectives s).Nonempty := by
  obtain ⟨z, a, b, hi, hlt, hz⟩ := levelObjectives_nonempty 0 hs
  exact ⟨z, 0, a, b, hi, hlt.le, hz⟩

end MathlibExt.Geometry.SphericalCodeHierarchy
