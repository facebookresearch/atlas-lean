# Robust tracing turns accurate private marginals into a contradiction

Let $D \in \{0,1\}^{n \times d}$ be the codebook of a fingerprinting code for $n$ users of length $d$ with security $\xi$ that is robust to a $\beta$ fraction of errors (Bun, Ullman and Vadhan, Definition 3.3). Call a word $c'$ feasible for a coalition $S$ in column $j$ if $c'_j = D_{ij}$ for some $i \in S$, a condition that binds only on the columns where all members of $S$ agree, and let $F_\beta(D_S)$ be the set of words that are feasible in all but at most $\beta d$ of the $d$ columns. Robustness means that, for every coalition $S$ and every word $c'$ computed from $D_S$, the joint event that $c' \in F_\beta(D_S)$ and tracing accuses nobody has probability at most $\xi$, and tracing accuses a user outside $S$ with probability at most $\xi$. Let $M$ be an $(\varepsilon,\delta)$-differentially private algorithm that is $(1/3, \beta)$-accurate for the $d$ one-way marginals: on every input, with probability at least $2/3$, it answers all but a $\beta$ fraction of them to within $1/3$ (Definition 2.3). Rounding the answers and running the tracer on the full codebook makes the code's output distribution $(\xi, \xi)$-re-identifiable from such answers (Theorem 3.5): on accurate answers the rounded word lies in $F_\beta(D)$, so tracing accuses nobody with probability at most $\xi$, and it accuses a user outside the coalition with probability at most $\xi$. Hence no such $M$ exists whenever $e^{-\varepsilon}(1 - \xi - 1/3)/n - \delta \ge \xi$ (Lemma 2.11 with $\gamma = \xi$; Lemma 2.10 in arXiv v2), in particular for $\varepsilon = O(1)$ and $\xi, \delta = o(1/n)$ (Theorem 3.5). Since codes robust to a $1/75$ fraction of errors with $\xi = o(1/n)$ exist with $n = \tilde\Omega(\sqrt d)$ users (Theorem 3.4), the one-way marginals on $\{0,1\}^d$ have sample complexity $\tilde\Omega(\sqrt d)$ for $(1/3, 1/75)$-accuracy and $(O(1), o(1/n))$-differential privacy (Corollary 3.6). The conclusion is not implied by $\xi, \delta = o(1/n)$ alone when $\varepsilon$ may grow with $n$.

## Proof sketch

Accuracy within $1/3$ on a column where all rows agree forces the rounded answer to equal the common bit, and on a column where the rows disagree every bit is feasible. So on the event that $M$ is accurate the rounded word is infeasible in at most $\beta d$ columns and lies in $F_\beta(D)$, and by robustness the probability that $M$ is accurate yet tracing accuses nobody is at most $\xi$; so some row is accused with probability at least $2/3 - \xi$. The event that row $i$ is accused is a post-processing of $M$'s output together with the codebook, so by differential privacy its probability changes by at most a factor $e^{\varepsilon}$ and an additive $\delta$ between $D$ and $D_{-i}$; on $D_{-i}$ row $i$ is outside the coalition of rows actually present, so its accusation is a false accusation, of probability at most $\xi$. Summing over the $n$ rows gives $n(e^{\varepsilon}\xi + \delta) \ge 2/3 - \xi$, a contradiction whenever $n(e^{\varepsilon}\xi + \delta) + \xi < 2/3$ (derived here; the statement above keeps the condition as Lemma 2.11 prints it).

## Depends on

- [Differential privacy](../../differential-privacy/differentially-private.md)
- [Fingerprinting codes](../../differential-privacy/fingerprinting-codes.md)
- [Error-robust fingerprinting security](../../differential-privacy/is-error-robust-fingerprinting-secure.md)

## Proof depends on

- [Tardos codes: optimal fully collusion-resilient fingerprinting](tardos-fingerprinting-code.md)

## Sources

- M. Bun, J. Ullman, S. Vadhan, "Fingerprinting Codes and the Price of Approximate Differential Privacy", STOC (2014); SIAM Journal on Computing 47 (2018), arXiv:1311.3158, Definition 3.3, Theorems 3.4 and 3.5, and Lemma 2.11.
