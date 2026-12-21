# The dimension of a low-rank decomposition bounds the rank and can be increased

Let $S$ be
a measurable space of states and $A$ a type of actions, and let a transition operator $T$, which
assigns to each pair $(x, a) \in S \times A$ a probability measure $T(\cdot \mid x, a)$ on $S$,
admit a low-rank decomposition with dimension $d$ (`AdmitsLowRankDecomposition`). Then:

1. the signed measures on $S$ that agree with some $T(\cdot \mid x, a)$ on every measurable set span
   a finite-dimensional real vector space of dimension at most $d$, so the rank of $T$, the
   dimension of the space that its transition laws span, is at most $d$;
2. $T$ admits a low-rank decomposition with every dimension $d' \ge d$.

So the dimension of a decomposition need not be the least one, nor the rank of $T$: by item 2 the
dimension $d + 1$ is admitted, and by item 1 it exceeds the rank.

Proof idea: every transition law is the combination $\sum_i \phi(x, a)_i \, \mu^{(i)}$ of the $d$
signed measures of the decomposition. Appending a zero coordinate to $\phi(x, a)$ and the zero
measure to $\mu$ keeps the factorization, the norm of $\phi(x, a)$ and the norms of the integrals,
and $\sqrt d \le \sqrt{d + 1}$.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1, a decomposition with dimension $d \in \mathbb{N}$; the source does not state this result.
