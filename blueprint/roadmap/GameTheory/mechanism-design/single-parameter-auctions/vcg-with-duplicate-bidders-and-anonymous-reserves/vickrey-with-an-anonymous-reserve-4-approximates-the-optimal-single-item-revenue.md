# Vickrey with an anonymous reserve 4-approximates the optimal single-item revenue

In a single-item environment with independent valuations, where each $F_i$ has a density that is continuous and positive on a bounded interval $[a_i, b_i] \subseteq [0, \infty)$, $a_i < b_i$ and each $F_i$ is regular (not necessarily identical), there is a common reserve price $r \ge 0$ such that the expected revenue of the Vickrey auction with reserve $r$ for every bidder is at least a quarter of the expected revenue of every truthful, individually rational mechanism with measurable rules and integrable payments. A random reserve distributed as the highest of $n$ fresh draws $v_{1'}, \dots, v_{n'}$, $v_{i'} \sim F_i$, already achieves this in expectation.

## Proof sketch

A single item is a matroid of rank one. By the duplicates result, the Vickrey auction in the duplicated environment earns at least half the optimal revenue. By symmetry within each pair, the winner is equally likely to be an original bidder or a duplicate, with the same conditional revenue, so the originals contribute at least a quarter. The revenue from original bidders in the duplicated auction equals that of the Vickrey auction among the originals with reserve $R = \max_i v_{i'}$, which is independent of the original values. Since $\mathbb{E}_R[\mathrm{Rev}(R)] \ge c$, some deterministic $r$ has $\mathrm{Rev}(r) \ge c$: otherwise $\mathrm{Rev}(R) < c$ almost surely and its expectation would be below $c$.

## Depends on

- [Single-parameter environments and VCG with reserves](../vcg-with-monopoly-reserves/single-parameter-environments-and-vcg-with-reserves.md)

## Proof depends on

- [VCG with duplicates 2-approximates the optimal revenue in matroid environments](vcg-with-duplicates-2-approximates-the-optimal-revenue-in-matroid-environments.md)

## Sources

- Jason D. Hartline and Tim Roughgarden, "Simple versus Optimal Mechanisms", Proceedings of the 10th ACM Conference on Electronic Commerce (EC 2009), 225–234, doi:10.1145/1566374.1566407 (conference version, course-hosted copy: https://courses.cs.duke.edu/compsci590.2/spring17/Hartline.Roughgarden-2009.pdf), Section 5, Theorem 5.1 and its proof.
