# Eventual coupling to the stationary Lindley workload

Under the assumptions of [the stationary Lindley workload theorem](stationary-lindley-workload-from-ergodic-increments.md), let $W^*$ be its stationary workload and take any almost surely finite real random initial value $W_0$ on the same probability space. Use the same increments to define $W_{n+1}=\max(0,W_n+Z_{n+1})$ for $n\ge0$. There is an almost surely finite, nonnegative integer-valued random time $\tau$ such that $W_n=W_n^*$ for all $n>\tau$. No independence of $W_0$ from the increments is needed. With total variation distance defined as the supremum of the absolute probability difference over Borel sets,

$$
d_{\rm TV}(\operatorname{Law}(W_n),\operatorname{Law}(W_0^*))\le P(\tau\ge n)\longrightarrow0.
$$

## Depends on

- [The stationary Lindley workload for ergodic increments](stationary-lindley-workload-from-ergodic-increments.md): the common-increment recursion, hypotheses and stationary reference workload.

## Proof depends on

- [Birkhoff pointwise ergodic theorem (ergodic case)](../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md): the forward sums tend to $-\infty$.

## Proof

For $n\ge1$, let $S_n=\sum_{j=1}^n Z_j$ and $R_{n,k}=\sum_{j=0}^{k-1} Z_{n-j}$ for $0\le k<n$, with $R_{n,0}=0$. Unrolling the recursion gives

$$
W_n=\max\bigl(\max_{0\le k<n}R_{n,k},\ S_n+W_0\bigr).
$$

For $n=1$ the suffix maximum is just zero. Each step adds the new increment to every previous term and takes a maximum with zero, which yields the same formula at the next step. The identical formula holds for $W_n^*$ with $W_0^*$ in place of $W_0$. The forward ergodic theorem gives $S_n/n\to E[Z_0]<0$ almost surely. Hence eventually both $S_n+W_0$ and $S_n+W_0^*$ are negative, so the two maxima coincide. The last time at which the workloads differ, with zero included when taking the maximum, is a measurable choice of $\tau$. Set $\tau=0$ on the null event where there are infinitely many mismatches.

For each Borel set $B$, the indicators of $W_n\in B$ and $W_n^*\in B$ can differ only if $W_n\ne W_n^*$. The absolute difference of their expectations is therefore at most $P(W_n\ne W_n^*)\le P(\tau\ge n)$. Take the supremum over $B$ and use stationarity of $W^*$; the last probability tends to zero by finiteness of $\tau$.

## Sources

- L. Györfi and G. Morvai, “Queueing for ergodic arrivals and services,” in *Limit Theorems in Probability and Statistics*, Vol. II, János Bolyai Mathematical Society, Budapest, 2002, pp. 127–141, [author copy](https://math.bme.hu/~morvai/publications/papers/GyorfiMorvai2002ARX.pdf), §2.1, Definition 1 and Theorem 1 (proof Step 3). The total variation bound follows from the coupling as above.
