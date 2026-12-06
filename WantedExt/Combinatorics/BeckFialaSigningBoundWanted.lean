/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Beck-Fiala signing bound for t-regular set systems
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.BeckFialaSigningBoundWanted

open scoped BigOperators

/-- The random Beck–Fiala signing bound (AIM problem list, Hereditary discrepancy and factorization
norms, Problem 1.2): the statement that there is `C > 0` such that, in the random set system on
`Fin m` elements and `Fin n` sets where each element lies in exactly `t` uniformly random sets
(membership `χ j i`), the set system has a signing `ε` whose row discrepancies `|∑ j, χ j i * ε j|`
are all at most `C * √t`, with (counting) probability tending to `1` as `m → ∞`. Only the set system
is randomized; the signing is existential. The constant `C` is uniform in `t`, `n`, and `m`. -/
def conjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (t n : ℕ), t ≤ n → ∀ δ : ℝ, 0 < δ →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        ((Finset.univ.filter (fun χ : Fin m → Fin n → Bool =>
            (∀ j, (Finset.univ.filter (fun i => χ j i)).card = t) ∧
            ∃ ε : Fin m → Bool, ∀ i, |∑ j : Fin m,
              (if χ j i then (if ε j then (1 : ℝ) else -1) else 0)| ≤
              C * Real.sqrt (t : ℝ))).card : ℝ) /
          (Finset.univ.filter (fun χ : Fin m → Fin n → Bool =>
            ∀ j, (Finset.univ.filter (fun i => χ j i)).card = t)).card
          ≥ 1 - δ

/--
The random Beck--Fiala signing bound `conjecture` holds: there is `C > 0` such that for all
`t ≤ n` and `δ > 0`, once `m` is large enough, at least a `1 - δ` fraction of the set systems on
`m` elements and `n` sets in which each element lies in exactly `t` sets have a signing whose
sum on every set is at most `C * √t` in absolute value.

The AIM problem list (Problem 1.2) reports Ezra and Lovett's bounds for random set systems in
which each element lies in `t` random sets: `O(√(t log t))` when there are at least as many sets
as elements, and `O(1)` when the number of elements is at least the number of sets to the power
`t`; it asks about the remaining range. Franks and Saks proved that a uniformly random `0/1`
matrix with `M` rows and `N` columns, each column having `t` ones, has `ℓ∞`-discrepancy at most
`2` with probability `1 - O(√(log N / N))` when `N = Ω(M³ log² M)`. The preprint of Guo, Fang
and Lu (arXiv:2609.11189, September 2026, not peer reviewed) claims the bound `3√(2πt)` for
every set system in which each element lies in at most `t` sets.

Source: AIM problem list, Hereditary discrepancy and factorization norms, Problem 1.2,
http://aimpl.org/hereddiscrep/1/; E. Ezra and S. Lovett, On the Beck-Fiala conjecture for
random set systems, APPROX/RANDOM 2016, LIPIcs 60, 29:1–29:10,
https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2016.29, Theorems 3 and 4; C. Franks and M. Saks,
On the discrepancy of random matrices with many columns, Random Structures Algorithms 57
(2020), no. 1, 64–96, https://doi.org/10.1002/rsa.20909, abstract; S. Guo, E. X. Fang and
J. Lu, Vector balancing via directional total variation, arXiv:2609.11189 (2026), abstract.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.BeckFialaSigningBoundWanted
