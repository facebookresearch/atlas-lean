# Fenner–Gurjar–Thierauf theorem: bipartite perfect matching in deterministic quasi-NC

While finding a perfect matching was long known to lie in randomized $\mathsf{NC}$ via the Isolation Lemma, bipartite perfect matching (and subsequently general perfect matching) can be derandomized to deterministic polylogarithmic parallel time with quasipolynomial processors.

**Theorem (Fenner, Gurjar, and Thierauf, 2016; Svensson and Tarnawski, 2017).** Given a bipartite graph $G = (U, V, E)$ on $n$ vertices, deciding whether $G$ has a perfect matching—and constructing one when it exists—can be solved deterministically by a uniform Boolean circuit family of depth $O(\log^2 n)$ and size $n^{O(\log n)}$ (that is, in $\mathrm{quasi}\text{-}\mathsf{NC}^2$).

By Svensson and Tarnawski (2017), the same deterministic $\mathrm{quasi}\text{-}\mathsf{NC}$ complexity holds for finding a perfect matching in arbitrary (non-bipartite) graphs.

## Depends on

- [Correctness of Hopcroft–Karp](card-le-hopcroft-karp.md)

## Proof depends on

- [Isolation lemma](../../../../Combinatorics/probabilistic-combinatorics/isolation-lemma.md)

## Expansion

Formalize the bipartite perfect-matching polytope, isolating weight assignments (under which the minimum-weight perfect matching is unique), and parallel $\mathsf{NC}^2$ reconstruction of a unique minimum-weight matching via determinants of polynomial-weight Edmonds matrices (Mulmuley–Vazirani–Vazirani). Prove the Fenner–Gurjar–Thierauf deterministic isolation theorem: construct in $O(\log n)$ rounds a sequence of $O(\log n)$ polynomially bounded weight functions $w_0, w_1, \dots, w_k$ such that restricting at round $i$ to minimum-$w_i$-weight edges eliminates all alternating cycles of length $\le 2^i$ (by derandomizing cycle isolation on the $O(n^2)$ short cycles of the matching polytope face at each step, using the fact that the girth doubles per round); combine them with powers of $n^{O(1)}$ into one quasi-polynomially bounded isolating weight function of $O(\log^2 n)$ bits.

## Sources

- S. Fenner, R. Gurjar, and T. Thierauf, "Bipartite perfect matching is in quasi-NC", *SIAM Journal on Computing* 50(3) (2021), STOC16-218–STOC16-235 (conference version: *STOC 2016*, 754–763).
- O. Svensson and J. Tarnawski, "The matching problem in general graphs is in quasi-NC", *Proceedings of the 58th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2017)*, 696–707.
