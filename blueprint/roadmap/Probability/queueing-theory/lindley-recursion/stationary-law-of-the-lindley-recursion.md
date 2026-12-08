# The supremum of the random walk is a stationary law of Lindley's recursion

Let $X_1,X_2,\ldots$ be i.i.d. real random variables on a probability space. Put $S_0=0$, $S_k=X_1+\cdots+X_k$ and $M_\infty=\sup_{k\ge0}S_k$, and assume that $M_\infty$ is finite almost surely. If $W$ has the law of $M_\infty$ and $X$ is independent of $W$ with the law of $X_1$, then $\max(0,W+X)$ has the law of $M_\infty$. Thus this law is stationary for Lindley's recursion $W_{n+1}=\max(0,W_n+X_{n+1})$ when the initial workload is independent of the increments.

## Background

- [Lindley's recursion and the maximum of the random walk](lindley-recursion-and-the-maximum-of-the-reversed-walk.md) gives the finite-time maximum representation when the recursion starts empty.

The dependent-increment stationary construction of Loynes is a separate result. This statement concerns invariance only, not uniqueness or convergence from another initial law.

## Expansion

Find a settling source for the forward-supremum fixed point with an independent fresh increment under the stated almost-sure finiteness assumption, or give a checked Lean proof. The cited negative-mean and finite-time results do not settle that exact statement.

## Sources

- L. Györfi and G. Morvai, *Queueing for ergodic arrivals and services*, in *Limit Theorems in Probability and Statistics*, Vol. II (2002), 127–141, [author copy](https://math.bme.hu/~morvai/publications/papers/GyorfiMorvai2002ARX.pdf), §2.1, Theorem 1, proof Steps 1–2 (pp. 2–3 of the author copy). Step 1 proves finiteness under the negative-mean hypothesis. Step 2 gives the shift identity for the backward workload.
- O. Boxma, O. Kella and M. Mandjes, *On fluctuation-theoretic decompositions via Lindley-type recursions*, *Stochastic Processes and their Applications* 165 (2023), 316–336, <https://doi.org/10.1016/j.spa.2023.09.004>, §3, (15)–(16), p. 321, for the finite-time recursion and maximum representation.
