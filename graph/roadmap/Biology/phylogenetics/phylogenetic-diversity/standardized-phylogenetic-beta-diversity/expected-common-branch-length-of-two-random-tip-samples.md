# Expected common branch length of two random tip samples

Let $T$ be a finite rooted tree with positive edge weights $w_e$ and tip set $S$, $|S| = s$. For an edge $e$ let $s(e)$ be the number of tips below $e$ (the tips reachable from its lower endpoint, that endpoint included), and, with $\binom{m}{r} = 0$ for $r > m$, put

$$p_e(r) = 1 - \frac{\binom{s(e)}{r} + \binom{s - s(e)}{r}}{\binom{s}{r}},$$

for $1 \le r \le s$. Let $1 \le a, b \le s$, and let $A$ and $B$ be independent and uniformly distributed on the $a$-element and on the $b$-element subsets of $S$. Then the [common branch length](common-branch-length.md) has expectation

$$\mathbb{E}\,\mathrm{CBL}(T,A,B) = \sum_{e} w_e\, p_e(a)\, p_e(b).$$

## Sources

- C. Tsirogiannis and B. Sandel, *Fast computations for measures of phylogenetic beta diversity*, PLoS ONE 11(4) (2016), e0151167, Theorem 3 and its proof (p. 7), with the notation of "Terminology and Notation" (p. 3). <https://doi.org/10.1371/journal.pone.0151167> (PMCID: PMC4824508)
