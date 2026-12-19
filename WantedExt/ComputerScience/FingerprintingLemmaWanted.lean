/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The fingerprinting lemma for estimating a random coin bias -/

@[expose] public section

open MeasureTheory

namespace Cslib.Crypto.Privacy

/-- **Fingerprinting lemma.** Let `n ≥ 1` and let `f : {±1}ⁿ → [-1, 1]` be any function, where
`{±1}` is the unit group `ℤˣ`. Draw `p` uniformly from `[-1, 1]` and then, given `p`, draw
`c = (c₁, …, cₙ) ∈ {±1}ⁿ` with independent coordinates of mean `p`, so that `c` has probability
`∏ᵢ ((1 + cᵢ p) / 2)`. Thus the expectation of `F(p, c)` over `p` and `c` is
`𝔼[F] = (1/2) ∫_{[-1, 1]} ∑_c (∏ᵢ ((1 + cᵢ p) / 2)) F(p, c) dp`. Write `c̄ = (∑ᵢ cᵢ) / n`
for the coordinate-wise mean of `c`. Then
`𝔼[f(c) ∑ᵢ (cᵢ - p) + 2 |f(c) - c̄|] ≥ 1/3`, and
`𝔼[(f(c) - p) ∑ᵢ (cᵢ - p)] ≥ 1/3 - 𝔼[(f(c) - p)²]`.

The hypotheses `_hn` and `_hf` state `n ≥ 1`, under which `c̄` is the mean of the coordinates,
and the range of `f`; the type does not use their proofs.

Sources: M. Bun, T. Steinke and J. Ullman, *Make Up Your Mind: The Price of Online Queries in
Differential Privacy*, SODA 2017, §3.2, Lemma 3.6 (the first inequality),
<https://arxiv.org/abs/1604.04618>. The second inequality is stated in this form by G. Kamath and
J. Ullman, *A Primer on Private Statistics*, Lemma 3.7, <https://arxiv.org/abs/2005.00010>, who
credit it to Bun, Steinke and Ullman. -/
public theorem_wanted fingerprinting_lemma (n : ℕ) (_hn : 1 ≤ n) (f : (Fin n → ℤˣ) → ℝ)
    (_hf : ∀ c, f c ∈ Set.Icc (-1) 1) :
    let E : (ℝ → (Fin n → ℤˣ) → ℝ) → ℝ := fun F ↦
      (1 / 2) * ∫ p in Set.Icc (-1 : ℝ) 1,
        ∑ c, (∏ i, (1 + ((c i : ℤ) : ℝ) * p) / 2) * F p c
    let cbar : (Fin n → ℤˣ) → ℝ := fun c ↦ (∑ i, ((c i : ℤ) : ℝ)) / n
    1 / 3 ≤ E (fun p c ↦ f c * ∑ i, (((c i : ℤ) : ℝ) - p) + 2 * |f c - cbar c|) ∧
      1 / 3 - E (fun p c ↦ (f c - p) ^ 2) ≤
        E (fun p c ↦ (f c - p) * ∑ i, (((c i : ℤ) : ℝ) - p))

end Cslib.Crypto.Privacy
