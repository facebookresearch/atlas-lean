/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Harer–Zagier series of linear chord diagrams of fixed genus

For `g ≥ 1` the generating function `𝐂_g(x) = ∑_m c_g(m) xᵐ` of linear chord diagrams of genus
`g` with `m` chords (`MetaMathlibExt.HarerZagier.chordSeries`) is
`∑_{n=2g}^{3g-1} κ_g(n) xⁿ / (1 - 4x)^{n + 1/2}` (Li–Reidys 2016, Theorem 2, after Harer and
Zagier), where the coefficients `κ_g(n)` of the recursion (2) (`MetaMathlibExt.HarerZagier.kappa`)
are natural numbers (Li–Reidys 2016, Theorem 3). Their positivity for `2g ≤ n < 3g` is
`MetaMathlibExt.HarerZagier.kappa_pos`.

Encodings: the power series lie in `ℚ⟦x⟧`, and `(1 - 4x)^{-(n + 1/2)}` is the `(2n + 1)`-st power
of the central binomial series `∑_k C(2k, k) xᵏ` (`MetaMathlibExt.HarerZagier.chordFormula`).

Sources: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Section 2, Theorems 2 and 3, equation (2); J. Harer and D. Zagier, *The
Euler characteristic of the moduli space of curves*, Invent. Math. 85 (1986); T. J. X. Li and
C. M. Reidys, *A combinatorial interpretation of the `κ*_g(n)` coefficients*, arXiv:1406.3162
(2014).
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.TopologicalChordDiagrams

@[expose] public section

namespace WantedExt.Combinatorics.Enumerative.TopologicalChordDiagramsWanted

open MetaMathlibExt.HarerZagier

/-- **Linear chord diagrams are counted by the Harer–Zagier series** (Li–Reidys 2016,
Theorem 2): for `g ≥ 1`, the generating function of linear chord diagrams of genus `g` is
`𝐂_g(x) = ∑_{n=2g}^{3g-1} κ_g(n) xⁿ / (1 - 4x)^{n + 1/2}`, that is
`chordSeries g = chordFormula g`.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 2, attributed there to J. Harer and D. Zagier, *The Euler
characteristic of the moduli space of curves*, Invent. Math. 85 (1986). -/
public theorem_wanted chordSeries_eq_chordFormula {g : ℕ} (hg : 1 ≤ g) :
    chordSeries g = chordFormula g

/-- **The coefficients `κ_g(n)` are integers** (Li–Reidys 2016, Theorem 3): for all `g` and `n`,
`κ_g(n)` is a natural number.

Source: T. J. X. Li and C. M. Reidys, *Statistics of topological RNA structures*,
arXiv:1606.06956 (2016), Theorem 3, attributed there to T. J. X. Li and C. M. Reidys, *A
combinatorial interpretation of the `κ*_g(n)` coefficients*, arXiv:1406.3162 (2014). -/
public theorem_wanted exists_nat_kappa_eq (g n : ℕ) :
    ∃ k : ℕ, kappa g n = k

end WantedExt.Combinatorics.Enumerative.TopologicalChordDiagramsWanted
