/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace MathlibExt.Economics.PhaseOneInflationWanted

/-- **The phase-one inflation is nonnegative.** Players and goods share a nonempty
finite index type `ι`; player `i` owns one unit of good `i`, so its income is `p i`.
Utility rates `u i j` are nonnegative, every player values some good positively,
and every good is valued positively by some player. If an allocation `x` is
nonnegative, prices `p` are strictly positive, each good has total allocation
`1 + θ`, and `∑ k, u i k * x i k ≥ u i j * p i / p j` whenever `u i j ≠ 0`,
then `0 ≤ θ`. This holds for every feasible point, without an optimality assumption.
Nonemptiness is explicit because an empty market makes all constraints vacuous.

Source: Y. Ye, "A path to the Arrow–Debreu competitive market equilibrium",
Mathematical Programming, https://doi.org/10.1007/s10107-006-0065-5, Section 3.2,
systems (19)–(20), Lemma 1 and its proof, pp. 19–20 of the author's manuscript
dated February 20, 2004, revised July 15, 2005; published pagination was not checked. -/
theorem_wanted phaseOneInflation_nonneg
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (u x : ι → ι → ℝ) (p : ι → ℝ) (θ : ℝ)
    (hu_nonneg : ∀ i j, 0 ≤ u i j)
    (hu_player : ∀ i, ∃ j, 0 < u i j)
    (hu_good : ∀ j, ∃ i, 0 < u i j)
    (hx_nonneg : ∀ i j, 0 ≤ x i j)
    (hp_pos : ∀ i, 0 < p i)
    (hsupply : ∀ j, ∑ i, x i j = 1 + θ)
    (hutility : ∀ i j, u i j ≠ 0 → u i j * p i / p j ≤ ∑ k, u i k * x i k) :
    0 ≤ θ

end MathlibExt.Economics.PhaseOneInflationWanted
