/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace MathlibExt.Economics.TailExponentWanted

/-- Finite-support moment function `φ(s) = ∑ i, w i * (a i) ^ s`, with real powers
via `Real.rpow`. -/
noncomputable def momentFn (n : ℕ) (a w : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ i, w i * Real.rpow (a i) s

/-- **The tail exponent equation has a unique positive root, above one.**
Let `α` take the finitely many positive values `a i` with weights `w i` summing to one,
with mean below one and some positively weighted value above one. Put
`φ(s) = ∑ i, w i * (a i) ^ s`. Then there is exactly one `μ > 0` with `φ(μ) = 1`;
moreover that `μ` exceeds `1`.

Finite support is modelled by `Fin n`; the weights `w` with `∑ i, w i = 1` give the law
of `α`, so `∑ i, w i * a i` is `𝔼[α]` and `∃ i, 0 < w i ∧ 1 < a i` is `ℙ(α > 1) > 0`
for finite support.

Source: J. Benhabib, A. Bisin and S. Zhu, "The distribution of wealth and fiscal policy
in economies with finitely lived agents", Econometrica 79(1):123–157, 2011,
https://doi.org/10.3982/ECTA8416 (version read: the typeset journal article): Section 3.1,
the condition `𝔼[α ^ μ] = 1` for the tail exponent in the i.i.d. case after Theorem 1, and
Appendix B, the proof of Theorem 1, parts (i) and (ii), with footnotes 57 and 58. -/
theorem_wanted tailExponent_unique_positive_root
    {n : ℕ} (a w : Fin n → ℝ)
    (hpos : ∀ i, 0 < a i)
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1)
    (hexp : ∑ i, w i * a i < 1)
    (hgt : ∃ i, 0 < w i ∧ 1 < a i) :
    (∃! μ, 0 < μ ∧ momentFn n a w μ = 1) ∧
    ∀ μ, 0 < μ → momentFn n a w μ = 1 → 1 < μ

end MathlibExt.Economics.TailExponentWanted
