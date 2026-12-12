# Minimum-vertex approximation of a polygonal chain in near-linear time

**Question (TOPP 24).** Under the $L_1$ metric, can the min-# problem for [vertex-restricted approximations of a polygonal
chain](error-of-a-vertex-restricted-approximation-of-a-polygonal-chain.md) be solved in time nearly linear in the number $n$
of vertices? That is, is there an algorithm that, for every polygonal chain $C$ with $n$ vertices and every $\varepsilon \ge 0$,
computes an $\varepsilon$-approximation of $C$ with the fewest vertices, among all approximations whose vertices are a
subsequence of those of $C$ and whose error, measured separately on each shortcut, is at most $\varepsilon$, in time
$O(n \log^c n)$ for some constant $c$?

Related Atlas material: [Fréchet distance of curves](../../curve-similarity/frechet-distance-of-curves.md).

## Depends on

- [Error of a vertex-restricted approximation of a polygonal chain](error-of-a-vertex-restricted-approximation-of-a-polygonal-chain.md)

## Proof depends on

The question does not assume an answer.

## Remarks

The source's claims beyond the statement above. The problem as posed reads: "Can an $n$-vertex polygonal curve be
simplified in time nearly linear in $n$?" (Statement), and "The goal is to compute a simplification that uses the fewest
vertices of the original curve while approximating it according to some prescribed error criterion. Quadratic-time
algorithms have been known for some time … and a recent algorithm achieves time $O(n^{4/3+\epsilon})$ for a certain error
criterion …" (Partial and Related Results); its status is "Open". Agarwal and Varadarajan give "An $O(n^{4/3+\delta})$-time
deterministic algorithm, for any $\delta > 0$, for the min-# problem under the $L_1$ metric" (Sec. 1.2, p. 276).

## Sources

- [The Open Problems Project, problem 24](https://topp.openproblem.net/p24), source file `Problems/P.000024` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement, Status/Conjectures ("Open") and Partial and Related Results.
- P. K. Agarwal and K. R. Varadarajan, "Efficient algorithms for approximating polygonal chains", *Discrete Comput. Geom.* 23 (2000), 273–291, <https://doi.org/10.1007/s004549910018>, read in the authors' copy <https://users.cs.duke.edu/~pankaj/publications/papers/curve-simpl.pdf>: Sec. 1.2, p. 276.
