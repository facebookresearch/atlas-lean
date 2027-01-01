# Fenner–Gurjar–Thierauf theorem: bipartite perfect matching in deterministic quasi-NC

Bipartite perfect matching can be derandomized to deterministic polylogarithmic parallel time with quasipolynomial circuit size.

**Theorem (Fenner, Gurjar, and Thierauf, 2016/2021).** Given a bipartite graph $G = (U, V, E)$ on $n$ vertices, deciding whether $G$ has a perfect matching and constructing one when it exists can be solved deterministically by a uniform Boolean circuit family of depth $O(\log^2 n)$ and size $n^{O(\log n)}$ (that is, in $\mathrm{quasi}\text{-}\mathsf{NC}^2$).

## Depends on

- [Perfect Matching](../../../GraphTheory/matchings-and-flows/matching-polytope/perfect-matching.md)
- [The class NC^k](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nck.md)

## Proof depends on

None.

## Informally uses

- [Isolation lemma](../../../Combinatorics/probabilistic-combinatorics/isolation-lemma.md)

## Expansion

Formalize the bipartite perfect-matching polytope, isolating weight assignments (under which the minimum-weight perfect matching is unique), and parallel $\mathsf{NC}^2$ reconstruction of a unique minimum-weight matching via determinants of polynomial-weight Edmonds matrices (Mulmuley–Vazirani–Vazirani; note that FGT derandomizes isolation rather than applying the randomized Isolation Lemma directly). Prove the Fenner–Gurjar–Thierauf deterministic isolation theorem: construct in $O(\log n)$ rounds a sequence of $O(\log n)$ polynomially bounded weight functions $w_0, w_1, \dots, w_k$ such that keeping at round $i$ only the edges of the perfect matchings of minimum $w_i$-weight among those left (not the edges of smallest weight) eliminates all alternating cycles of length $\le 2^{i+1}$ (using FGT's cycle-counting lemma bounding, for even $\lambda$, the number of cycles of length $\le 2\lambda$ in a graph of girth $> \lambda$ by $O(n^4)$, allowing deterministic hitting-set isolation of those $O(n^4)$ cycles per round); combine them with powers of $n^{O(1)}$ into one quasi-polynomially bounded isolating weight function of $O(\log^2 n)$ bits. (The subsequent extension to non-bipartite general graphs in $\mathrm{quasi}\text{-}\mathsf{NC}^3$ by Svensson and Tarnawski, FOCS 2017 belongs on its own companion page.)

## Sources

- S. Fenner, R. Gurjar, and T. Thierauf, "Bipartite perfect matching is in quasi-NC", *SIAM Journal on Computing* 50(3) (2021), STOC16-218–STOC16-235 (conference version: *STOC 2016*, 754–763).
