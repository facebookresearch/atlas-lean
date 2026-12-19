# Alon–Babai–Itai: maximal independent sets with pairwise independence

Alon, Babai and Itai gave a simple randomized parallel algorithm for maximal independent sets, running in $O(\log n)$ expected time on a CRCW PRAM and $O(\log^2 n)$ on an EREW PRAM, whose rounds need only pairwise-independent choices from a polynomial-size sample space, which yields a deterministic NC algorithm.

**Theorem (Alon, Babai and Itai, 1986).** Let $G = (V, E)$ be a finite simple undirected graph with $n = |V| \ge 2$ vertices (for $n = 1$ the single vertex is the answer), $m = |E|$ edges (isolated vertices allowed) and maximum degree $\Delta$. (a) There is a randomized parallel algorithm that always outputs a maximal independent set of $G$ and whose expected running time is $O(\log n)$ on a CRCW PRAM with $O(n + m\Delta)$ processors, and $O(\log^2 n)$ on an EREW PRAM with $O(n + m)$ processors. (b) In each round of the algorithm the random choices need only be pairwise independent, and such choices can be drawn uniformly from an explicit sample space of size polynomial in $n$. Running all points of the sample space in parallel and keeping one that achieves at least the expected progress gives a deterministic algorithm with polylogarithmic running time and polynomially many processors, so the maximal independent set problem is in $\mathrm{NC}$.

## Expansion

One round acts on the current graph $H$ (initially $G$) and the current independent set $I$ (initially empty). Every vertex of degree $0$ in $H$ is added to $I$ and deleted. Every other vertex $v$ is *marked* with probability $p_v$ close to $1/(2 d_H(v))$, the marks being pairwise independent. For every edge $\{u, v\}$ of $H$ with both endpoints marked, the endpoint that is smaller in the order of pairs $(d_H(v), v)$ (degree first, ties broken by vertex index) is unmarked. The remaining marked vertices form an independent set $S$; $S$ is added to $I$, and $S$ together with all its neighbours is deleted from $H$. The algorithm stops when $H$ is empty, and the result is a maximal independent set of $G$ because every deleted vertex is in $I$ or adjacent to a vertex of $I$. The analysis shows that, using only pairwise independence of the marks (through a second-moment, inclusion–exclusion lower bound on the probability that a vertex has a marked neighbour that survives), the expected number of edges deleted in a round is at least $c\,|E(H)|$ for an absolute constant $c > 0$. Hence the expected number of rounds is $O(\log n)$ (as $m \le n^2$), and each round takes $O(1)$ time on the CRCW PRAM with the stated processors, or $O(\log n)$ time on the EREW PRAM.

For (b), marks with the required probabilities (up to a constant factor) and pairwise independence are produced from a uniformly random point of a sample space $\Omega$ of size polynomial in $n$ (for example, from linear functions over a finite field of size polynomial in $n$). Because the expected progress over a uniform point of $\Omega$ is at least $c\,|E(H)|$, some point of $\Omega$ achieves progress at least $c\,|E(H)|$; evaluating the round for all points of $\Omega$ simultaneously, with $|\Omega| \cdot (n + m)$ processors, and selecting such a point deterministically guarantees deletion of at least a $c$ fraction of the edges in every round, hence $O(\log n)$ rounds.

Key unstated prerequisites needed before this node is ready for formalization:

- Luby-type selection rounds: the selected set is independent, and deleting it with its neighbourhood preserves extendability to a maximal independent set.
- Pairwise independent random variables and second-moment (inclusion–exclusion) lower bounds that need only pairwise independence.
- The progress lemma: one round deletes at least an absolute constant fraction of the current edges in expectation.
- Explicit pairwise independent sample spaces of polynomial size with prescribed marginal probabilities up to a constant factor, and the averaging argument that some sample point achieves the expected progress.

## Depends on

- [Is Pairwise Independent](../../../TheoryOfComputation/counting-complexity/counting-and-the-polynomial-hierarchy/is-pairwise-independent.md)
- [EREW legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/erew.md)

## Proof depends on

- [Is Pairwise Independent](../../../TheoryOfComputation/counting-complexity/counting-and-the-polynomial-hierarchy/is-pairwise-independent.md)
- [Luby's selection step yields an independent set](luby-select-is-indep-set.md)
- [Variance of the sample mean under pairwise independence](../../../Probability/laws-of-large-numbers/variance-sample-mean-of-pairwise.md)
- [EREW legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/erew.md)

## Sources

- N. Alon, L. Babai and A. Itai, “A fast and simple randomized parallel algorithm for the maximal independent set problem”, *Journal of Algorithms* 7(4) (1986), 567–583, [doi:10.1016/0196-6774(86)90019-2](https://doi.org/10.1016/0196-6774(86)90019-2) (main results as stated in the abstract: the CRCW and EREW running times and processor counts, and the use of pairwise independence; the small sample spaces and the resulting derandomization are in the body of the paper).
