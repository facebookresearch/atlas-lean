# Kahn–Kim: sorting under partial information with $O(\log e(P))$ comparisons

Kahn and Kim gave a polynomial-time algorithm that sorts a set of elements consistent with a known partial order $P$ using a number of comparisons within a constant factor of the information-theoretic lower bound $\log_2 e(P)$, where $e(P)$ is the number of linear extensions.

**Theorem (Kahn–Kim, 1995).** Let $P$ be a partial order on an $n$-element set $X$, $n \ge 1$, known to be consistent with an unknown linear order of $X$, which can be queried only by comparing two elements; let $e(P) \ge 1$ be the number of linear extensions of $P$. Every comparison algorithm that determines the unknown linear order uses at least $\log_2 e(P)$ comparisons in the worst case. Conversely, there are an absolute constant $C$ and a deterministic algorithm, running in time polynomial in $n$, that determines the linear order using at most $C \log_2 e(P)$ comparisons (in particular none when $P$ is already linear, $e(P) = 1$).

## Expansion

The lower bound is the information-theoretic count: a comparison tree that distinguishes $e(P)$ outcomes has height at least $\log_2 e(P)$. For the upper bound, let $\bar P$ be the incomparability graph of $P$ and $H(\bar P)$ its graph entropy with respect to the uniform distribution on $X$, the minimum of $-\frac{1}{n}\sum_{x \in X} \log_2 a_x$ over points $a$ of the stable set polytope of $\bar P$; it is computable to any desired accuracy in polynomial time, by the ellipsoid method or because stable sets of a comparability graph's complement are chains of $P$. Kahn and Kim prove two facts. First, $n H(\bar P)$ and $\log_2 e(P)$ are within constant factors of each other: $\log_2 e(P) \le n H(\bar P) \le c_1 \log_2 e(P)$ for an absolute constant $c_1$, with $H(\bar P) = 0$ exactly when $P$ is linear. Second, a comparison-selection lemma: if $P$ is not linear, one can find in polynomial time two incomparable elements $x, y$ such that, for each of the two outcomes $x < y$ and $y < x$, the entropy of the incomparability graph of the extended partial order is smaller than $n H(\bar P)$ by at least an absolute constant $c_2 > 0$ (measured as $n H$). Iterating the lemma, the potential $n H(\bar P)$ decreases by $c_2$ per comparison and starts at most $c_1 \log_2 e(P)$, so the algorithm stops after at most $(c_1/c_2) \log_2 e(P)$ comparisons with a linear order.

Key unstated prerequisites needed before this node is ready for formalization:

- Comparison trees and the counting lower bound $\log_2 e(P)$.
- Graph entropy of a graph with respect to a probability distribution, defined through the stable set polytope, and its polynomial-time computability for incomparability graphs.
- The two-sided comparison between $n H(\bar P)$ and $\log_2 e(P)$.
- The comparison-selection lemma guaranteeing a constant decrease of $n H$ for both outcomes of a well-chosen comparison.

## Depends on

- [Comparison trees](comparison-trees.md)

## Proof depends on

- [Comparison trees](comparison-trees.md)
- [A binary tree with n! leaves has height at least log n!](../lower-bound-for-comparison-sorting/factorial-le-two-pow-height.md)
- [Shannon entropy](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Sources

- J. Kahn and J. H. Kim, “Entropy and Sorting”, *Journal of Computer and System Sciences* 51(3) (1995), 390–399, [doi:10.1006/jcss.1995.1077](https://doi.org/10.1006/jcss.1995.1077) (main theorem, stated in Section 1).
