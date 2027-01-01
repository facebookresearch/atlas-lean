# McGeoch–Sleator: an $H_k$-competitive randomized paging algorithm

McGeoch and Sleator gave the partition algorithm, a randomized online paging algorithm with cache size $k$ that is $H_k$-competitive against an oblivious adversary, matching for universes of at least $k + 1$ pages the lower bound of Fiat et al. and settling the optimal randomized ratio of paging.

**Theorem (McGeoch–Sleator, 1991).** Consider paging with a cache of $k \ge 1$ pages over a universe of pages of any size, with unit cost per fault; the online algorithm and the offline optimum start from the same initial cache. The partition algorithm $\mathrm{PART}$ is a randomized online algorithm such that, against an oblivious adversary, for every finite request sequence $\sigma$,

$$
\mathbb{E}\bigl[\mathrm{cost}_{\mathrm{PART}}(\sigma)\bigr] \le H_k \cdot \mathrm{OPT}(\sigma) + c,
$$

where $H_k = \sum_{i=1}^{k} 1/i$, $\mathrm{OPT}(\sigma)$ is the optimal offline number of faults, and $c$ is a constant independent of $\sigma$. If the universe has at least $k + 1$ pages, then no randomized online paging algorithm is $(c', b)$-competitive against an oblivious adversary with $c' \lt H_k$ (Fiat, Karp, Luby, McGeoch, Sleator and Young), so $H_k$ is then exactly the optimal randomized competitive ratio. If the universe has at most $k$ pages, every page fits in the cache, each page faults at most once, and the lower bound does not apply.

## Expansion

The partition algorithm maintains, from the request history, the offline layer structure of paging: a partition of the pages into sets ordered by when the offline optimum could have last been forced to fetch them, together with labels counting how many cache slots the offline optimum may be devoting to each set. It keeps a probability distribution on cache configurations determined by this partition, and on each request it updates the partition and moves to the new distribution by a random choice that transfers as little probability mass as necessary. The analysis shows, by a potential argument over the partition structure, that the expected number of faults on each portion of the request sequence is at most $H_k$ times the increase of the offline optimum on that portion, plus an amount that telescopes into the constant $c$.

Key unstated prerequisites needed before this node is ready for formalization:

- Paging as an online problem, randomized online algorithms against an oblivious adversary.
- The offline layer characterization of the sets of possible offline caches after a request prefix.
- The harmonic lower bound $H_k$ for randomized paging on universes of at least $k + 1$ pages.
- The potential argument bounding the expected faults of the partition algorithm.

## Depends on

- [Paging as an online problem](../competitive-paging/paging-problem.md)
- [Randomized online strategies against an oblivious adversary](../competitive-analysis/randomized-online-strategies.md)
- [The randomized marking algorithm and the harmonic lower bound for paging](../competitive-paging/randomized-marking-algorithm-and-the-harmonic-lower-bound.md)

## Proof depends on

- [Paging as an online problem](../competitive-paging/paging-problem.md)
- [Randomized online strategies against an oblivious adversary](../competitive-analysis/randomized-online-strategies.md)
- [The randomized marking algorithm and the harmonic lower bound for paging](../competitive-paging/randomized-marking-algorithm-and-the-harmonic-lower-bound.md)

## Sources

- L. A. McGeoch and D. D. Sleator, “A strongly competitive randomized paging algorithm”, *Algorithmica* 6(1-6) (1991), 816–825, [doi:10.1007/bf01759073](https://doi.org/10.1007/bf01759073) (main result as stated in the abstract: the partition algorithm is $H_k$-competitive).
