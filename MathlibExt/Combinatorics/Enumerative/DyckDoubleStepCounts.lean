/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.NondecreasingDyckSubwords
import all MathlibExt.Combinatorics.Enumerative.NondecreasingDyckSubwords
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Double up and down steps of non-decreasing Dyck paths

A nonempty inner path gains one double up-step when prefixed by an up step. Marking it in
the first-return decomposition gives its generating function. Double down-steps have the
same count on each path, since the path has equally many up and down steps.
-/

open DyckStep PowerSeries Finset
namespace MetaMathlibExt.DoubleStepCounts
open nondecreasingDyck_subword_UUU (enumerator enum_paths emptyWeight enum_empty)
open nondecreasingDyck_subword_U_pow (marked Flat)
local notation "𝒙" => (PowerSeries.X : PowerSeries (Polynomial ℤ))
local notation "𝒚" => PowerSeries.C (Polynomial.X : Polynomial ℤ)
local notation "F" => nondecreasingDyckSubwordBivariateGF [U, U]

private lemma prefixMark (g : DyckWord → Prop) [DecidablePred g] (hg : g 0) :
    enumerator (marked g 1 true) = 1 + 𝒚 * (enumerator (marked g 1 false) - 1) := by
  have hw (p : DyckWord) : marked g 1 true p = emptyWeight p +
      Polynomial.X * (marked g 1 false p - emptyWeight p) := by
    by_cases h : p = 0
    · subst p
      have h₁ : nondecreasingDyck_subword_U_pow.count 1 (U :: (0 : DyckWord).toList) = 0 := rfl
      have h₀ : nondecreasingDyck_subword_U_pow.count 1 (0 : DyckWord).toList = 0 := rfl
      simp [marked, emptyWeight, hg, h₀, h₁]
    · have hn := DyckWord.toList_ne_nil.mpr h
      have hh := p.head_eq_U hn
      have hs : nondecreasingDyck_subword_U_pow.starts 1 p.toList = true := by
        rcases he : p.toList with _ | ⟨a,l⟩
        · exact (hn he).elim
        · have : a = U := by simpa [he] using hh
          rw [this]; rfl
      by_cases hgp : g p <;>
        simp [marked, emptyWeight, h, hgp, nondecreasingDyck_subword_U_pow.count_up, hs,
          pow_succ']
  rw [← enum_empty]
  ext1 n
  simp only [map_add, coeff_C_mul, map_sub, enum_paths, hw, sum_add_distrib, mul_sum,
    ← sum_sub_distrib]

private lemma bivariate : (1 - 𝒙 - 2 * 𝒙 * 𝒚 + 𝒙 ^ 2 * 𝒚 ^ 2) * F = 𝒙 * (1 - 𝒙 * 𝒚) := by
  let B := enumerator (marked Flat 1 true)
  have hb := prefixMark Flat nondecreasingDyck_subword_U_pow.flat_zero
  rw [nondecreasingDyck_subword_U_pow.flat_series] at hb
  change B = 1 + 𝒚 * ((1 + 𝒙 * B) - 1) at hb
  have hg := nondecreasingDyck_subword_U_pow.marked_series 1
  have hp := prefixMark IsNondecreasingDyckPath nondecreasingDyck_subword_U_pow.good_zero
  rw [nondecreasingDyck_subword_U_pow.good_series] at hp
  change enumerator (marked IsNondecreasingDyckPath 1 true) = 1 + 𝒚 * (1 + F - 1) at hp
  rw [hp] at hg
  change 1 + F = 1 + 𝒙 * (1 + 𝒚 * (1 + F - 1) + B * F) at hg
  linear_combination (1 - 𝒙 * 𝒚) * hg + 𝒙 * F * hb

local notation "𝒛" => (PowerSeries.X : PowerSeries ℤ)

private lemma pair_tally (a : DyckStep) (l : List DyckStep) :
    dyckSubwordCount [a, U] l + dyckSubwordCount [a, D] l +
      (if l.getLast? = some a then 1 else 0) = l.count a := by
  induction l with
  | nil => cases a <;> rfl
  | cons b l ih =>
    cases l with
    | nil => cases a <;> cases b <;> decide
    | cons c l =>
      simp only [nondecreasingDyck_subword_UD.count_pair_cons, List.getLast?_cons_cons,
        List.count_cons] at ih ⊢
      cases a <;> cases b <;> cases c <;> simp_all <;> omega

private lemma equal_pairs (p : DyckWord) :
    dyckSubwordCount [D, D] p.toList = dyckSubwordCount [U, U] p.toList := by
  by_cases h : p = 0
  · subst p; rfl
  · have hlast : p.toList.getLast? = some D := by
      simp [List.getLast?_eq_some_getLast (DyckWord.toList_ne_nil.mpr h), p.getLast_eq_D]
    have hu := pair_tally U p.toList
    have hd := pair_tally D p.toList
    rw [hlast] at hu hd
    simp only [Option.some.injEq, reduceCtorEq, ↓reduceIte, add_zero] at hu hd
    have htr := nondecreasingDyck_subword_UD.count_eq p h
    have hbal := p.count_U_eq_count_D
    omega

private lemma totalGF :
    (1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2 * nondecreasingDyckSubwordTotalGF [U, U] = 𝒛 ^ 2 * (1 - 𝒛 + 𝒛 ^ 2) := by
  have h : F = 𝒙 * 1 - 𝒙 * (𝒙 * (𝒚 * 1)) + 𝒙 * F +
      𝒙 * (𝒚 * F + 𝒚 * F) - 𝒙 * (𝒙 * (𝒚 * (𝒚 * F))) := by
    linear_combination bivariate
  have e := congrArg nondecreasingDyck_subword_UUU.value h
  simp [nondecreasingDyck_subword_UUU.value, PowerSeries.map_X, PowerSeries.map_C] at e
  have d := congrArg nondecreasingDyck_subword_UUU.slope h
  simp only [nondecreasingDyck_subword_UUU.slope_sub, nondecreasingDyck_subword_UUU.slope_add,
    nondecreasingDyck_subword_UUU.slope_X, nondecreasingDyck_subword_UUU.slope_Y,
    nondecreasingDyck_subword_UUU.slope_one, nondecreasingDyck_subword_UUU.slope_F [U, U]
      (by decide +kernel), map_one] at d
  simp [nondecreasingDyck_subword_UUU.value, PowerSeries.map_C] at d
  linear_combination (1 - 3 * 𝒛 + 𝒛 ^ 2) * d + (2 * 𝒛 - 2 * 𝒛 ^ 2) * e

private lemma closed (n : ℕ) (hn : 1 ≤ n) : 10 * nondecreasingDyck_subword_UUU.total [U, U] n =
    nondecreasingDyck_subword_UUU.closedForm (-10) 7 6 (-5) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 | 2 | 3 | 4 => decide +kernel
    | k + 5 =>
      have hz : coeff ((k + 1) + 4) (𝒛 ^ 2 * (1 - 𝒛 + 𝒛 ^ 2)) = 0 := by
        rw [show 𝒛 ^ 2 * (1 - 𝒛 + 𝒛 ^ 2) = 𝒛 ^ 2 - 𝒛 ^ 3 + 𝒛 ^ 4 by ring]
        simp only [map_sub, map_add, coeff_X_pow]
        split_ifs <;> omega
      rw [nondecreasingDyck_subword_UUU.total_rec _ _ totalGF (k + 1) hz,
        nondecreasingDyck_subword_UUU.closedForm_rec (-10) 7 6 (-5) (k + 1)]
      linear_combination 6 * ih (k + 1 + 3) (by omega) (by omega) -
        11 * ih (k + 1 + 2) (by omega) (by omega) +
        6 * ih (k + 1 + 1) (by omega) (by omega) - ih (k + 1) (by omega) (by omega)

end MetaMathlibExt.DoubleStepCounts

namespace MetaMathlibExt

open DyckStep
local notation "𝒙" => (PowerSeries.X : PowerSeries (Polynomial ℤ))
local notation "𝒚" => PowerSeries.C (Polynomial.X : Polynomial ℤ)
local notation "𝒛" => (PowerSeries.X : PowerSeries ℤ)

/-- **Generating functions and closed form for the subwords $UU$ and $DD$ in non-decreasing Dyck
paths.** Let $w$ be $UU$ or $DD$. For $n \ge 0$ let $\mathcal{D}_n$ be the set of non-decreasing
Dyck paths of semilength $n$, let $\#_w(P)$ be the number of occurrences of the subword $w$ in a
path $P$, and let $d_w(n) = \sum_{P \in \mathcal{D}_n} \#_w(P)$. Let
$F_w(x, y) = \sum_{n \ge 1} \sum_{P \in \mathcal{D}_n} y^{\#_w(P)} x^n$, a power series in $x$
with coefficients in $\mathbb{Z}[y]$, and $D_w(x) = \sum_{n \ge 0} d_w(n) x^n$ in
$\mathbb{Z}[[x]]$. Then $(1 - x - 2xy + x^2 y^2) F_w(x, y) = x (1 - xy)$ and
$(1 - 3x + x^2)^2 D_w(x) = x^2 (1 - x + x^2)$, and for every $n \ge 1$,
$$10\, d_w(n) = (7 - 10n) F_{2n} + (6n - 5) L_{2n},$$
where $F_k$ and $L_k$ are the Fibonacci and Lucas numbers ($F_0 = 0$, $F_1 = 1$, $L_0 = 2$,
$L_1 = 1$).

Source: Flórez, Junes, Montoya, and Ramírez, *Counting Subwords in Non-Decreasing
Dyck Paths*, Journal of Integer Sequences 28 (2025), Article 25.1.6, Theorem 3
(`jis-2025-25.1.6-thm-3`). -/
public theorem nondecreasingDyck_subword_UU_DD (w : List DyckStep)
    (hw : w = [U, U] ∨ w = [D, D]) :
    (1 - 𝒙 - 2 * 𝒙 * 𝒚 + 𝒙 ^ 2 * 𝒚 ^ 2) * nondecreasingDyckSubwordBivariateGF w =
      𝒙 * (1 - 𝒙 * 𝒚) ∧
    ((1 - 3 * 𝒛 + 𝒛 ^ 2) ^ 2) * nondecreasingDyckSubwordTotalGF w = 𝒛 ^ 2 * (1 - 𝒛 + 𝒛 ^ 2) ∧
    ∀ n : ℕ, 1 ≤ n →
      10 * (nondecreasingDyckSubwordTotal w n : ℤ) =
        (7 - 10 * (n : ℤ)) * (Nat.fib (2 * n) : ℤ) + (6 * (n : ℤ) - 5) * (lucasNumber (2 * n) : ℤ)
    := by
  have hu : ∀ n : ℕ, 1 ≤ n → 10 * (nondecreasingDyckSubwordTotal [U, U] n : ℤ) =
      (7 - 10 * (n : ℤ)) * (Nat.fib (2 * n) : ℤ) +
        (6 * (n : ℤ) - 5) * (lucasNumber (2 * n) : ℤ) := by
    intro n hn
    have h := DoubleStepCounts.closed n hn
    change 10 * (nondecreasingDyckSubwordTotal [U, U] n : ℤ) = _ at h
    simpa only [nondecreasingDyck_subword_UUU.closedForm, neg_mul, sub_eq_add_neg, add_comm] using h
  rcases hw with rfl | rfl
  · exact ⟨DoubleStepCounts.bivariate, DoubleStepCounts.totalGF, hu⟩
  · have hF : nondecreasingDyckSubwordBivariateGF [D, D] =
        nondecreasingDyckSubwordBivariateGF [U, U] := by
      unfold nondecreasingDyckSubwordBivariateGF
      simp_rw [DoubleStepCounts.equal_pairs]
    have hT (n : ℕ) : nondecreasingDyckSubwordTotal [D, D] n =
        nondecreasingDyckSubwordTotal [U, U] n := by
      unfold nondecreasingDyckSubwordTotal
      simp_rw [DoubleStepCounts.equal_pairs]
    have hG : nondecreasingDyckSubwordTotalGF [D, D] = nondecreasingDyckSubwordTotalGF [U, U] := by
      unfold nondecreasingDyckSubwordTotalGF
      simp_rw [hT]
    simp only [hF, hT, hG]
    exact ⟨DoubleStepCounts.bivariate, DoubleStepCounts.totalGF, hu⟩

end MetaMathlibExt
