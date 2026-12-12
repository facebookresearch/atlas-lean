/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/NumberTheory/DuffinSchaefferConjecture.lean` (leanprover/lean-eval),
problem `annals_duffin_schaeffer_conjecture` at commit 38361be884302c7edce1908c4aef8296eb2cb27e,
and `LeanEval/NumberTheory/DuffinSchaeffer.lean` (leanprover/lean-eval), problem
`duffin_schaeffer` at the same commit.
Copyright 2026 Lean FRO, LLC.
Authors: Katerina Hristova, Kevin Buzzard (`annals_duffin_schaeffer_conjecture`);
Kim Morrison (`duffin_schaeffer`).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

The theorem statements are adapted from these sources; the first was taken there from
https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2020-192-1-DuffinSchaefferConjecture.lean. The proofs are new.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.CatlinDivergence
public import MathlibExt.NumberTheory.DuffinSchaeffer.Core
public import MathlibExt.NumberTheory.DuffinSchaeffer.HausdorffDimension
public import MathlibExt.NumberTheory.DuffinSchaeffer.LargeValues
public import MathlibExt.NumberTheory.DuffinSchaeffer.Overlap
public import MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment
public import MathlibExt.NumberTheory.DuffinSchaeffer.Theorem1
public import MathlibExt.NumberTheory.DuffinSchaeffer.UnitCircle

/-!
# The Duffin–Schaeffer conjecture

D. Koukoulopoulos and J. Maynard (*On the Duffin–Schaeffer conjecture*, Ann. of Math. 192 (2020),
251–307) proved the Duffin–Schaeffer conjecture. This file assembles the proof:

* `MathlibExt.NumberTheory.DuffinSchaeffer.dsCore`: their Theorem 1 for `ψ : ℕ → ℝ`, from the
  overlap estimate (a corrected form of their Lemma 5.3, with the indicator
  $2M(q, r) \ge \gcd(q, r)$, after Pollington and Vaughan), the case of large values
  (their Lemma 5.2) and the second moment bound (their Proposition 5.4, proved here following
  M. Hauke-Treuer, S. Vazquez and A. Walker, *Proving the Duffin–Schaeffer conjecture without GCD
  graphs*, arXiv:2404.15123v2);
* `theorem_1`, `theorem_2_b` and `corollary_3`: their Theorem 1, Theorem 2(b) (Catlin's
  conjecture, divergent case) and Corollary 3 (the Hausdorff dimension of $\mathcal{A}(\psi)$);
* `duffin_schaeffer`: the conjecture on the circle $\mathbb{R}/\mathbb{Z}$, with Mathlib's
  `addWellApproximable`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

/-- **Koukoulopoulos–Maynard Theorem 1 for $\psi : \mathbb{N} \to \mathbb{R}$.** If $\psi \ge 0$
and $\sum_q \psi(q)\varphi(q)/q$ diverges, then the set of real numbers lying in
$\mathcal{A}_q(\psi)$ for infinitely many $q$ has Lebesgue measure $1$. -/
theorem dsCore : DSCore :=
  dsCore_of overlapEstimate secondMomentBound largeValuesStatement

end MathlibExt.NumberTheory.DuffinSchaeffer

namespace MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture

open NNReal ENNReal MeasureTheory
open scoped Nat

/-- **Koukoulopoulos–Maynard Theorem 1 (Duffin–Schaeffer conjecture).** Let $\psi$ be a function
from the positive integers to the nonnegative reals such that the series
$\sum_{q \ge 1} \psi(q)\varphi(q)/q$ diverges, where $\varphi$ is Euler's totient function. Let
$\mathcal{A}(\psi)$ be the set of real numbers $\alpha \in [0, 1]$ for which
$|\alpha - a/q| \le \psi(q)/q$ has infinitely many solutions with $a$ a natural number, $q$ a
positive integer and $\gcd(a, q) = 1$. Then $\mathcal{A}(\psi)$ is a Borel set and has
Lebesgue measure $1$.

Source: D. Koukoulopoulos and J. Maynard, `On the Duffin-Schaeffer conjecture`, Annals of Math,
192 (1) 2020. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge
(v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2020-192-1-DuffinSchaefferConjecture.lean.
Via leanprover/lean-eval@38361be, problem `annals_duffin_schaeffer_conjecture`.
-/
theorem theorem_1 (ψ : ℕ+ → ℝ≥0) (hdivergence : ¬ Summable fun q ↦ (ψ q * φ q) / q) :
    MeasurableSet (𝒜 ψ) ∧ volume (𝒜 ψ) = 1 :=
  theorem1Statement_of_dsCore DuffinSchaeffer.dsCore ψ hdivergence

/-- **Koukoulopoulos–Maynard Theorem 2(b) (Catlin's conjecture, divergent case).** Let $\psi$
be a function from the positive integers to the nonnegative reals, and for each positive integer
$q$ let $\psi^*(q) = \varphi(q) \cdot \sup \{\psi(n)/n : n \text{ a positive integer with }
q \mid n\}$, where $\varphi$ is Euler's totient function and the supremum is taken in
$[0, \infty]$. Let $\mathcal{K}(\psi)$ be the set of real numbers $\alpha \in [0, 1]$ for which
$|\alpha - a/q| \le \psi(q)/q$ has infinitely many solutions with $a$ a natural number and $q$ a
positive integer such that $a \le q$. If $\sum_{q \ge 1} \psi^*(q) = \infty$, then
$\mathcal{K}(\psi)$ is a Borel set and has Lebesgue measure $1$.

Source: D. Koukoulopoulos and J. Maynard, `On the Duffin-Schaeffer conjecture`, Annals of Math,
192 (1) 2020. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge
(v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2020-192-1-DuffinSchaefferConjecture.lean.
Via leanprover/lean-eval@38361be, problem `annals_duffin_schaeffer_conjecture`.
-/
theorem theorem_2_b (ψ : ℕ+ → ℝ≥0) (hψ : ∑' q, ψ_star ψ q = ∞) :
    MeasurableSet (𝒦 ψ) ∧ volume (𝒦 ψ) = 1 :=
  theorem_2_b_of_theorem1 theorem_1 ψ hψ

/-- **Koukoulopoulos–Maynard Corollary 3 (Hausdorff dimension of $\mathcal{A}$).** Let $\psi$
be a function from the positive integers to $[0, 1/2]$. Let $\mathcal{A}(\psi)$ be the set of
real numbers $\alpha \in [0, 1]$ for which $|\alpha - a/q| \le \psi(q)/q$ has infinitely many
solutions with $a$ a natural number, $q$ a positive integer and $\gcd(a, q) = 1$. Let $s(\psi)$
be the infimum, taken in the nonnegative reals (where the empty set has infimum $0$), of the
real numbers $\beta \ge 0$ for which the series $\sum_{q \ge 1} \varphi(q) (\psi(q)/q)^{\beta}$
converges, where $\varphi$ is Euler's totient function. Then the Hausdorff dimension of
$\mathcal{A}(\psi)$ equals $\min(s(\psi), 1)$.

Source: D. Koukoulopoulos and J. Maynard, `On the Duffin-Schaeffer conjecture`, Annals of Math,
192 (1) 2020. Statement taken from https://github.com/ImperialCollegeLondon/AnnalsChallenge
(v1.0.0, e32eb14), AnnalsChallenge/AnnalsOfMathematics/2020-192-1-DuffinSchaefferConjecture.lean.
Via leanprover/lean-eval@38361be, problem `annals_duffin_schaeffer_conjecture`.
-/
theorem corollary_3 (ψ : ℕ+ → ℝ≥0) (hψ : ∀ n, ψ n ∈ Set.Icc 0 (1 / 2)) :
    dimH (𝒜 ψ) = min (s_inf ψ) 1 :=
  corollary_3_of_theorem1 theorem_1 ψ hψ

end MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture

namespace MathlibExt.NumberTheory.DuffinSchaefferWanted.NumberTheory.DuffinSchaeffer

open MeasureTheory

-- The namespace repeats `NumberTheory` because it mirrors the source's namespace.
set_option linter.dupNamespace false in
/-- **Duffin–Schaeffer conjecture on the unit circle.** Let $(\delta_n)_{n \in \mathbb{N}}$ be a
sequence of nonnegative real numbers. Let $W$ be the set of points $x$ of the circle
$\mathbb{R}/\mathbb{Z}$ such that, for infinitely many positive integers $n$, the distance from $x$
to some point of additive order exactly $n$ is less than $\delta_n$. Then $W$ has measure $1$ for
the Haar measure of total mass $1$ on $\mathbb{R}/\mathbb{Z}$ if and only if the series
$\sum_{n} \varphi(n)\,\delta_n$ diverges, where $\varphi$ is Euler's totient function.

The points of additive order exactly $n$ are the reduced fractions $a/n$ modulo $1$.

Source: D. Koukoulopoulos and J. Maynard, 'On the Duffin-Schaeffer conjecture', Ann. of Math. 192
(2020), 251-307, https://doi.org/10.4007/annals.2020.192.1.5. Via leanprover/lean-eval@38361be,
problem `duffin_schaeffer`.
-/
theorem duffin_schaeffer (δ : ℕ → ℝ) (hδ : ∀ n, 0 ≤ δ n) :
    volume (addWellApproximable UnitAddCircle δ) = 1 ↔
      ¬ Summable fun n : ℕ => n.totient * δ n :=
  MathlibExt.NumberTheory.DuffinSchaeffer.duffin_schaeffer_of_dsCore
    MathlibExt.NumberTheory.DuffinSchaeffer.dsCore δ hδ

end MathlibExt.NumberTheory.DuffinSchaefferWanted.NumberTheory.DuffinSchaeffer
