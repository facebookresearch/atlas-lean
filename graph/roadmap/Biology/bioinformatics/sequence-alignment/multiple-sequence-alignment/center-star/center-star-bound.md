# Center-star approximation

**Center-star approximation** (Gusfield 1993, Theorem 3.1): hypotheses are
a gap scoring with zero self-costs `s x x = 0` for every `x : Option α` (`hdiag`, which covers
`s none none = 0`), the triangle inequality (`htria`), explicit symmetry (`hsymm`), at least two
strings (`hk`), the `pairDist` characterization (`hD_le`, `hD_att`), a center index `c : Fin k`
whose input string minimizes the center total over the inputs,
`∑ j, D (X c) (X j) ≤ ∑ j, D (X i) (X j)` for every `i : Fin k` (`hcenter`, Gusfield's selection
rule), an alignment `Ac` satisfying the induced pairwise cost equality
`inducedValue s Ac c i = D (X c) (X i)` for every `i` (`hproj`; `Ac` is not required to erase to
`X`), and any alignment `Astar` whose rows erase to `X` (`hstar`; Gusfield's optimal alignment is a
special case). Conclusion: `k * V(Ac) ≤ 2 * (k - 1) * V(Astar)`. The star
bound `V_{ij}(Ac) ≤ D (X c) (X i) + D (X c) (X j)` is not assumed; it follows from `hproj` and the
triangle inequality.

## Sources

- Gusfield (1993), Theorem 3.1 (via Lemma 3.1).
