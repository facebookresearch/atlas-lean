# The supremum of the random walk is a stationary law of Lindley's recursion

Let $X_1,X_2,\ldots$ be i.i.d. real random variables on a probability space. Put $S_0=0$, $S_k=X_1+\cdots+X_k$ and $M_\infty=\sup_{k\ge0}S_k$, and assume that $M_\infty$ is finite almost surely. If $W$ has the law of $M_\infty$ and $X$ is independent of $W$ with the law of $X_1$, then $\max(0,W+X)$ has the law of $M_\infty$. Thus this law is stationary for Lindley's recursion $W_{n+1}=\max(0,W_n+X_{n+1})$ when the initial workload is independent of the increments.

## Proof depends on

- [Independent π-systems generate independent σ-algebras](../../foundations/independent-events-and-random-variables/pi-systems-and-independence/i-indep.md)

## Proof

Set $S'_0=0$, $S'_k=X_2+\cdots+X_{k+1}$ and $M'=\sup_{k\ge0}S'_k$. Each finite block of the shifted sequence has the same law as the corresponding original block, by the i.i.d. assumption. The finite maxima therefore have the same laws, and the events that all of the first $n$ sums are at most a given threshold decrease to the corresponding event for the supremum. Thus $M'$ has the law of $M_\infty$ and is finite almost surely.

Independence of the increments gives independence of $X_1$ from the finite cylinders of the shifted sequence. Those cylinders form a π-system generating $\sigma(X_2,X_3,\ldots)$, so $X_1$ is independent of that σ-algebra and hence of its measurable function $M'$. Splitting the supremum at the first step gives

$$
\max(0,X_1+M')=\max\bigl(0,\sup_{k\ge1} S_k\bigr)=M_\infty
$$

almost surely. The pair $(X,W)$ has the same joint law as $(X_1,M')$, which proves the claim.

## Background

- [Lindley's recursion and the maximum of the random walk](lindley-recursion-and-the-maximum-of-the-reversed-walk.md) gives the finite-time maximum representation when the recursion starts empty.

The dependent-increment stationary construction of Loynes is a separate result. This statement only gives invariance of the law, not uniqueness or convergence from another initial law.

## Sources

- L. Györfi and G. Morvai, *Queueing for ergodic arrivals and services*, in *Limit Theorems in Probability and Statistics*, Vol. II (2002), 127–141, [author copy](https://math.bme.hu/~morvai/publications/papers/GyorfiMorvai2002ARX.pdf), §2.1, Theorem 1, proof Steps 1–2 (pp. 2–3 of the author copy). Step 2 proves the same supremum-shift identity for the backward workload. Step 1 uses a negative mean to establish finiteness in their theorem; here finiteness is assumed, and the i.i.d. hypothesis gives independence of the new increment from the backward workload.
- O. Boxma, O. Kella and M. Mandjes, *On fluctuation-theoretic decompositions via Lindley-type recursions*, *Stochastic Processes and their Applications* 165 (2023), 316–336, <https://doi.org/10.1016/j.spa.2023.09.004>, §3, (15)–(16), p. 321, for the finite-time recursion and maximum representation.
