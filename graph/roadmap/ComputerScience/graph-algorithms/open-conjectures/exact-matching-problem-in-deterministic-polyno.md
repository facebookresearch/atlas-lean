# Exact perfect matching with a prescribed number of red edges in deterministic polynomial time

Does there exist a deterministic polynomial-time algorithm that decides, for a graph whose edges are colored red or blue and an integer $k$, whether the graph has a perfect matching with exactly $k$ red edges? The problem has a randomized polynomial-time algorithm and is not known to be NP-hard.

**Problem.** The input is a simple undirected graph $G=(V,E)$ with $n=|V|$ vertices, a partition $E = R \cup B$ of its edges into red and blue edges, and an integer $k$ with $0 \le k \le n/2$, encoded in the standard way. The answer is yes if and only if there is a perfect matching $M \subseteq E$ (pairwise disjoint edges covering $V$) with $|M \cap R| = k$. Graphs with $n$ odd, or with no perfect matching, are no-instances.

**Question.** Is this decision problem in $\mathsf{P}$, that is, solvable by a deterministic Turing machine in time polynomial in $n$? A deterministic polynomial-time algorithm that also outputs such a matching when one exists would answer the search version too.

## Depends on

None.

## Proof depends on

None.

## What would settle it

- A positive answer: a deterministic polynomial-time decision procedure, for instance a deterministic identity test for the univariate-weighted Pfaffians and determinants that the randomized algorithm evaluates.
- A negative answer: a proof that the problem is not in $\mathsf{P}$, which would separate $\mathsf{P}$ from $\mathsf{RP}$ since the problem lies in $\mathsf{RP}$; NP-hardness would put $\mathsf{NP}$ inside $\mathsf{RP}$.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Papadimitriou and Yannakakis posed the problem in 1982. Mulmuley, Vazirani and Vazirani place it in randomized $\mathsf{NC}$, hence in $\mathsf{RP}$, by isolating a minimum-weight perfect matching with random weights and reading coefficients of a determinant ([Isolating weights determine the minimum perfect matching through the determinant](../../randomized-algorithms/algebraic-perfect-matching-tests/mvv-isolating-determinant.md)). A general deterministic polynomial identity test would derandomize this approach ([Deterministic polynomial identity testing](../../../TheoryOfComputation/randomized-and-quantum-complexity/deterministic-polynomial-identity-testing.md)).

## Sources

- C. H. Papadimitriou and M. Yannakakis, "The complexity of restricted spanning tree problems", Journal of the ACM 29(2) (1982) 285–309, [doi:10.1145/322307.322309](https://doi.org/10.1145/322307.322309).
- K. Mulmuley, U. V. Vazirani and V. V. Vazirani, "Matching is as easy as matrix inversion", Combinatorica 7(1) (1987) 105–113, [doi:10.1007/BF02579206](https://doi.org/10.1007/BF02579206).
