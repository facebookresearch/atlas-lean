# A face-codimension lower bound on covariance rank

Let $G$ be a finite loopless multigraph on $2m$ vertices, with $m$ a nonnegative integer. Fix feasible labelled edge marginals $x$ and a probability law $p$ of maximum entropy among the perfect-matching laws with those marginals. Let $s$ be the number of labels with $x_e>0$, and let $C$ be the covariance of the indicators centered at $x_e$ and divided by $\sqrt{x_e}$ on those labels. Then

$$
s\le 4m+\operatorname{rank}C.
$$

In particular, the lower bound $s-4m$ is on the rank over the reals. The marginal $x$ need not maximize any function on the polytope.

## Depends on

- [An entropy-maximizing law at fixed matching marginals](maximizing-law.md)
- [Positive semidefiniteness and trace of the normalized matching covariance](covariance-trace.md)

## Proof sketch

On the positive edge coordinates, consider directions preserving every vertex degree and every tight odd cut. This space of two-sided directions along the face through $x$ has codimension at most $2|V|$. A short step in either direction stays feasible. Averaging laws at the two ends gives a law at $x$; its support is contained in that of the entropy maximizer. After coordinatewise division by $\sqrt{x_e}$, the face directions therefore lie in the span of the centered normalized indicators of matchings with $p_M>0$. This coordinate change is injective, and the dimension of that span is the covariance rank.

## Sources

- [The active face space](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Face.lean#L57-L95) and [its coarse codimension bound](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Face.lean#L236-L249).
- [Midpoint support and normalized face directions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/MatchingCovariance.lean#L34-L98); [rank of a weighted Gram matrix](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Covariance.lean#L74-L108); [`matching_covariance_rank`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/MatchingCovariance.lean#L106-L132).
