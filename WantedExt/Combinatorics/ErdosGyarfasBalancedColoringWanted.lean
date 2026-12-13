/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2

/-!
# Erdős–Gyárfás balanced-coloring conjecture (Erdős problem #617)

Records the Erdős–Gyárfás balanced-coloring conjecture (optimization constant `101a`, asserting
that the cutoff $R = C_{101}$ equals $3$) as a `theorem_wanted` target.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.ErdosGyarfasBalancedColoringWanted

/-- **Erdős–Gyárfás balanced-coloring conjecture (Erdős problem #617).** For every integer
$r \ge 3$ and every $r$-coloring $c$ of the unordered pairs (edges) of the complete graph
$K_{r^2 + 1}$, there exist a subset $S$ of $r + 1$ vertices and a color $k \in \operatorname{Fin} r$
such that no edge between distinct vertices of $S$ receives color $k$ (equivalently, the edges
spanned by $S$ use at most $r - 1$ colors).

The condition $r \ge 3$ is necessary: for $r = 2$, coloring $K_5$ as two complementary $5$-cycles
leaves every $3$-vertex subset with both colors. As of 13 December 2026, *Optimization Constants
in Mathematics* (constant 101a, commit `e43a740f04d2439fee8818e1def909ad3f679ae9`)
records that Erdős and Gyárfás (1999) proved $r = 3$ and $r = 4$, and notes unrefereed 2026
preprints and formalizations settling $r \le 12$ and proving upper cutoffs down to
$25{,}000{,}000$, while the full conjecture $C_{101} = 3$ remains open; this `theorem_wanted`
target neither proves nor assumes it.

Source: P. Erdős and A. Gyárfás, *Split and balanced colorings of complete graphs*, Discrete
Mathematics **200** (1999), 79–86, https://doi.org/10.1016/S0012-365X(98)00323-9; D. Davis,
P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026), constant
101a at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/101a.md. -/
public theorem_wanted erdosGyarfasBalancedColoringConjecture (r : ℕ) (hr : 3 ≤ r)
    (c : Sym2 (Fin (r ^ 2 + 1)) → Fin r) :
    ∃ (S : Finset (Fin (r ^ 2 + 1))) (missing : Fin r),
      S.card = r + 1 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c s(u, v) ≠ missing

end MathlibExt.Combinatorics.ErdosGyarfasBalancedColoringWanted
