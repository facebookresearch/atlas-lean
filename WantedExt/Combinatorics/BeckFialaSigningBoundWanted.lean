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

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AIM-COMBINATORICS-0037`), CC BY 4.0. -/

open scoped BigOperators

/-- The statement, in the setting of the AIM problem list's Problem 1.2 (Hereditary discrepancy and
factorization norms), that there is `C > 0` such that for all `t ≤ n` and all `δ > 0` there is `M`
such that for every `m ≥ M`, among the set systems `χ : Fin m → Fin n → Bool` on `m` elements and
`n` sets in which each element lies in exactly `t` sets (`χ j i` says that element `j` lies in set
`i`), the fraction that have a signing `ε : Fin m → Bool` whose signed sum on every set `i` is at
most `C * √t` in absolute value is at least `1 - δ`. Only the set system is counted; the signing is
existential. Stated as a proposition only. -/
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
`conjecture` in full, as a statement: there is `C > 0` such that for all `t ≤ n` and `δ > 0`, once
`m` is large enough, at least a `1 - δ` fraction of the set systems on `m` elements and `n` sets in
which each element lies in exactly `t` sets have a signing whose sum on every set is at most
`C * √t` in absolute value.

Franks and Saks (2020, Theorem 1.9; arXiv v2) prove, for a random `t`-sparse matrix `M` with `m`
rows and `n` columns in their notation (each column chosen uniformly at random from the vectors with
`t` ones and `m - t` zeroes; their `m` rows are the declaration's `n` sets and their `n` columns its
`m` elements), that "If `n = Ω(m³ log² m)` then `disc(M) ≤ 2` with probability at least
`1 − O(√(m log n / n))`". By Franks–Saks (2020, Theorem 1.9, proved in their Section 3 for
$0 < t < m$ in their notation), taking $n$ and $t$ fixed and $m \to \infty$ (in the declaration's
notation) gives the statement with $C = 2$ for $0 < t < n$; the cases $t = 0$ and $t = n$, each with
a single set system, are immediate. The AIM problem list (Problem 1.2) is set in the same random
model: it reports Ezra and Lovett's bounds `O(√(t log t))` when there are at least as many sets as
elements and `O(1)` when the number of elements is at least the number of sets to the power `t`, and
asks about the remaining range. The preprint of Guo, Fang and Lu (arXiv:2609.11189, September 2026,
unrefereed) claims the bound `3√(2πt)` for every set system in which each element lies in at most
`t` sets.

Source: C. Franks and M. Saks, On the discrepancy of random matrices with many columns, Random
Structures Algorithms 57 (2020), no. 1, 64–96, https://doi.org/10.1002/rsa.20909, Theorem 1.9
(quoted from arXiv:1807.04318v2); AIM problem list, Hereditary discrepancy and factorization norms,
Problem 1.2, http://aimpl.org/hereddiscrep/1/; E. Ezra and S. Lovett, On the Beck-Fiala conjecture
for random set systems, APPROX/RANDOM 2016, LIPIcs 60, 29:1–29:10,
https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2016.29, Theorems 3 and 4; S. Guo, E. X. Fang and J.
Lu, Vector balancing via directional total variation, arXiv:2609.11189 (2026), abstract.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.BeckFialaSigningBoundWanted
