# Lindley's recursion and the maximum of the random walk

Let $X_1, X_2, \dots$ be real numbers and define $W_0 = 0$, $W_n = \max(0, W_{n-1} + X_n)$; for the single-server first-come first-served queue with service times $B_n$ and interarrival times $A_{n+1}$, the waiting times satisfy this recursion with $X_n = B_{n-1} - A_n$. By Lindley duality, $W_n = \max_{0 \le k \le n}(s_n - s_k)$ with $s_k = X_1 + \dots + X_k$, the walk maximum of the reversed list $X_n, \dots, X_1$. If the $X_i$ are i.i.d., $W_n$ has the law of $M_n = \max_{0 \le k \le n} S_k$ for the random walk $S_k = X_1 + \dots + X_k$. Since $M_n$ increases to $M_\infty = \sup_{k \ge 0} S_k \in [0, \infty]$, $P(W_n \le x) \to P(M_\infty \le x)$ for every real $x$: when $M_\infty$ is almost surely finite this is convergence in distribution of $W_n$ to $M_\infty$, and otherwise mass escapes to $+\infty$ and $W_n$ has no limit law on $\mathbb{R}$. $M_\infty$ is almost surely finite exactly when $X_1 = 0$ almost surely (then $M_\infty = 0$) or $S_k \to -\infty$ almost surely; the latter holds when $E|X_1| < \infty$ and $E[X_1] < 0$, that is $E[B] < E[A]$ for integrable service and interarrival times. The stationary-workload construction of Loynes for stationary ergodic inputs and the Pollaczek–Khinchine formula $E[W_\infty] = \lambda E[B^2]/(2(1-\rho))$ for Poisson arrivals with $\rho = \lambda E[B] < 1$ and $E[B^2] < \infty$ are separate statements.

## Proof depends on

- [Lindley duality](../../random-walks/maximal-segment-score-of-a-random-sequence/lindley-eq-walk-max-reverse.md): pathwise, $W_n$ is the maximum of the partial sums of the reversed increments.
- [Permutation invariance of an i.i.d. product law](../../distributions/discrete/negative-binomial-and-beta-binomial-distribution/sample-rank-law/map-comp-perm-pi.md): reversal preserves the product law of the i.i.d. increment vector. Taking successive partial sums therefore gives the same law for the two finite paths.
- [Finite-horizon reflected walk maximum law](../../random-walks/ident-distrib-endpoint-prefix-max.md): $W_n$ has the law of the forward maximum $M_n$, including the empty sum $S_0=0$.
- [Continuity from above of a finite measure](../../correlation-inequalities/harris-fkg-bk/harris-inequality/ih-tendsto-measure-real-i-inter.md): for each real $x$, the events $\{M_n\le x\}$ decrease to $\{M_\infty\le x\}$.
- [Properties of a real distribution function](../../distributions/distribution-functions/properties-of-distribution-functions/distribution-function-properties.md): a real probability law has distribution function tending to $1$ at $+\infty$, whereas the finite-threshold limit tends to $P(M_\infty<\infty)$.
- [Random-walk dichotomy](../../random-walks/drift-and-oscillation-of-random-walks/random-walk-dichotomy-zero.md): the all-zero walk and a walk tending to $-\infty$ have finite supremum. In each of the other two almost-sure alternatives, drift to $+\infty$ or oscillation, the walk is unbounded above.
- [Strong law of large numbers](../../distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md): for integrable i.i.d. increments with mean $m<0$, $S_n/n\to m$ almost surely, so $S_n\to-\infty$ almost surely.

## Expansion

Check the waiting-time indexing against Adan and Resing, §7.5, (7.10), and the scope of the reversal and limit statements against Boxma, Kella and Mandjes, §3, (15)–(16) and Remark 4. The infinite-horizon statement needs settled sources for the limit at every finite threshold, including escape to $+\infty$, and for the finiteness criterion without any moment assumption.

## Background

- [Reversing the score sequence does not change the weighted average](../../random-walks/maximal-segment-score-of-a-random-sequence/score-expect-reverse.md): reversal of an i.i.d. sequence on a finite alphabet preserves its law.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, lecture notes, Eindhoven University of Technology, <https://www.win.tue.nl/~iadan/queueing.pdf>, §7.5 (equation (7.10))
- O. Boxma, O. Kella and M. Mandjes, "On fluctuation-theoretic decompositions via Lindley-type recursions", arXiv:2212.01811, 2022, <https://arxiv.org/abs/2212.01811>, equations (15)–(16) and Remark 4
