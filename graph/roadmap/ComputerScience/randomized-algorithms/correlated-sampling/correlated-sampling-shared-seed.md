# Holenstein's correlated sampling from a distribution-independent seed

Let $P$ and $Q$ be probability distributions on a finite nonempty set $\Omega$ with decidable equality and the discrete $\sigma$-algebra. Write $\delta = \frac12\sum_{x\in\Omega}|P(x)-Q(x)|$ for their total variation distance.

Two parties share an i.i.d. sequence $(x_n,u_n)$ of uniform points of $\Omega\times[0,1]$, whose law does not depend on $P$ or $Q$. Each outputs the first $x_n$ with $u_n<P(x_n)$ (respectively $u_n<Q(x_n)$), returning a fixed $d\in\Omega$ if no such point occurs. For each party this fallback event has probability zero. The outputs have laws $P$ and $Q$ respectively, and differ with probability at most $2\delta/(1+\delta)\le 2\delta$.

**Finite seed.** Suppose $L$ is a positive integer and $P(x)=c(x)/L$, $Q(x)=e(x)/L$ for nonnegative integer counts. Each count vector sums to $L$. In $\Omega\times\{0,\ldots,L-1\}$ the first party owns the $L$ cells $(x,u)$ with $u<c(x)$, and the second owns the $L$ cells with $u<e(x)$. The parties share a uniformly random ordering of the whole grid. Each outputs the label $x$ of its first owned cell. These outputs again have laws $P$ and $Q$ respectively, and differ with probability at most $2\delta$.

## Proof sketch

The first point of an i.i.d. sequence lying in a region of positive probability is distributed as one point conditioned on the region; under the graph of $P$ its first coordinate has law $P$. If the first point under the graph of $\max(P, Q)$ lies under $\min(P, Q)$, both parties output it; the two regions have areas $(1 + \delta)/|\Omega|$ and $(1 - \delta)/|\Omega|$.

## Sources

- T. Holenstein, "Parallel Repetition: Simplifications and the No-Signaling Case", Theory of Computing, 2009.
