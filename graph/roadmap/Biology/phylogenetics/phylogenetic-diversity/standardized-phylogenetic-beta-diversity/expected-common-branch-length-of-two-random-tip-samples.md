# Expected common branch length of two random tip samples

Let $T$ be a finite rooted tree with positive edge weights $w_e$ and tip set $S$, $|S| = s$. For an edge $e$ let $s(e)$ be the number of tips below $e$, and, with $\binom{m}{r} = 0$ for $r > m$, put

$$p_e(r) = 1 - \frac{\binom{s(e)}{r} + \binom{s - s(e)}{r}}{\binom{s}{r}},$$

the probability that a uniform $r$-element sample of tips, $1 \le r \le s$, has at least one tip below $e$ and at least one tip not below $e$. Let $1 \le a, b \le s$, and let $A$ and $B$ be independent and uniformly distributed on the $a$-element and on the $b$-element subsets of $S$. Then the [common branch length](common-branch-length.md) has expectation

$$\mathbb{E}\,\mathrm{CBL}(T,A,B) = \sum_{e} w_e\, p_e(a)\, p_e(b).$$

## Depends on

- [Common branch length](common-branch-length.md)

## Proof depends on

- [Common branch length](common-branch-length.md), for the sum of shared-edge indicators weighted by branch length and for when an edge lies in $T(A)$.
- [Marked items in a uniform random sample](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md), for the probability $\binom{s-m}{r}/\binom{s}{r}$ that a uniform $r$-element sample misses a given set of $m$ tips, including when $r=s$.

## Expansion

By linearity, $\mathbb{E}\,\mathrm{CBL} = \sum_e w_e \Pr[e \in T(A)]\Pr[e\in T(B)]$ using independence of $A$ and $B$. By the definition of $T(A)$, an edge $e$ lies outside $T(A)$ exactly when all of $A$ or none of $A$ lies below $e$. Since $a \ge 1$, these two events are disjoint, and they happen for $\binom{s(e)}{a}$ and for $\binom{s-s(e)}{a}$ of the $\binom{s}{a}$ equally likely samples.

## Sources

- C. Tsirogiannis and B. Sandel, *Fast computations for measures of phylogenetic beta diversity*, PLoS ONE 11(4) (2016), e0151167, Theorem 3 (p. 7). <https://doi.org/10.1371/journal.pone.0151167> (PMCID: PMC4824508)
