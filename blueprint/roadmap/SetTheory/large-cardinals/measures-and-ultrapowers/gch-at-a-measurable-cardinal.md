# The generalized continuum hypothesis cannot first fail at a measurable cardinal

Let $\kappa$ be a [measurable cardinal](../measurable-cardinal.md) and suppose that $2^\lambda = \lambda^+$ for every infinite cardinal $\lambda < \kappa$. Then $2^\kappa = \kappa^+$.

Koepke fixes a [normal](normal-ultrafilter.md), nonprincipal, $\kappa$-complete ultrafilter $U$ on $\kappa$ and codes each $X \subseteq \kappa$ by the function $i \mapsto h_i(X \cap i)$, where $h_i$ injects $\mathcal{P}(i)$ into $i^+$ for infinite $i$ (the infinite ordinals below $\kappa$ form a set in $U$). Distinct sets give functions that differ on a final segment of $\kappa$, hence on a set in $U$, and all of these functions lie below the successor function $i \mapsto i^+$. Such a family of pairwise $U$-almost disjoint functions has at most $\kappa^+$ members, because the diagonal function $i \mapsto i$ has $<_U$-rank exactly $\kappa$ for a normal $U$.

## Depends on

- [Measurable cardinal](../measurable-cardinal.md)

## Proof depends on

- [A cardinal is measurable if and only if it carries a normal measure](measurable-iff-normal-ultrafilter.md)
- [Normal ultrafilter](normal-ultrafilter.md)

## Sources

- P. Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>: Section 22, Lemmas 178, 180 and 181 and Theorem 182 with its proof.
- K. J. Williams, *Math 655 lecture notes, Part 1.1: Measurable cardinals*, 2019, <https://kamerynjw.net/teaching/2019/math655/part1.1.pdf>: Corollary 32, proved there through the ultrapower embedding.
