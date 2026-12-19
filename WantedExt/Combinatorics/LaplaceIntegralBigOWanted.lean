/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MetaMathlibExt

@[expose] public section

open MeasureTheory

/-- **Big-O bound for a Laplace integral at a finite-order zero.** Let $\varepsilon>0$,
let $k\ge 1$ be an integer and let $\ell>0$ be real. Let $A:[0,\varepsilon]\to\mathbb R$
be Lebesgue integrable with $A(x)=O(x^\ell)$ as $x\to0^+$. Let
$\phi:[0,\varepsilon]\to\mathbb R$ be continuous, with $\phi(x)>0$ for every
$0<x\le\varepsilon$ and $\phi(x)/x^k\to1$ as $x\to0^+$. Then, as the real parameter
$\lambda\to+\infty$,
$$\int_0^\varepsilon A(x)\,e^{-\lambda\phi(x)}\,dx
=O\!\left(\lambda^{-(1+\ell)/k}\right).$$
The integer $k$ is rendered as `k : ℕ` with `1 ≤ k`; powers with a real exponent
are `Real.rpow`, and both one-sided limits are `nhdsWithin 0 (Set.Ioi 0)`.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer,
*Analytic Combinatorics in Several Variables*, expanded second edition,
Cambridge University Press, 2024, Ch. 4, §4.1, the exact monomial integral (4.3)
and Remark 4.2, printed p. 108; Lemma 4.3 and its proof, printed p. 109.
https://acsvproject.com/PemantleWilsonMelczer23.pdf
-/
theorem_wanted laplace_integral_bigO_finite_order_zero
    {ε : ℝ} (hε : 0 < ε)
    {k : ℕ} (hk : 1 ≤ k)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    {A φ : ℝ → ℝ}
    (hA_int : Integrable A (volume.restrict (Set.Icc 0 ε)))
    (hA_bigO : Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) A
      fun x : ℝ => Real.rpow x ℓ)
    (hφ_cont : ContinuousOn φ (Set.Icc 0 ε))
    (hφ_pos : ∀ x ∈ Set.Ioc 0 ε, 0 < φ x)
    (hφ_lim : Filter.Tendsto (fun x : ℝ => φ x / x ^ k)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1)) :
    Asymptotics.IsBigO Filter.atTop
      (fun lam : ℝ => ∫ x in Set.Icc 0 ε, A x * Real.exp (-lam * φ x) ∂volume)
      fun lam : ℝ => Real.rpow lam (-(1 + ℓ) / (k : ℝ))

end

end MetaMathlibExt
