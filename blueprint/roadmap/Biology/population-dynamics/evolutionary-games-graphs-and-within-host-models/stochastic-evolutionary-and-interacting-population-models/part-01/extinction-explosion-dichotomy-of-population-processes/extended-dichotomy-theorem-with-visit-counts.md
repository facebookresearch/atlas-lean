# Extended dichotomy theorem with visit counts

This page asks how little of the past a population process must condition on for the extinction–explosion dichotomy to hold almost surely. Jagers' classical theorem conditions on the entire past. Here the condition uses only the current size and a count of earlier visits to small sizes.

Let $\mathbb P$ be a probability measure. Let $X_1,X_2,\dots$ be non-negative random variables (population sizes), indexed by the steps $n=1,2,\dots$, where $X_n$ is the size at step $n$. For $n\ge2$, $X_1,\dots,X_{n-1}$ are the sizes at the steps before step $n$, and $X_{n-1}$ is the size at step $n-1$. For $n=1$ there are no earlier sizes. The sizes are **absorbing at $0$**: $X_n=0$ implies $X_k=0$ for all $k\ge n$. For each positive integer $m$, $\kappa_m(X_1,\dots,X_{n-1})$ is the number of indices $k<n$ with $X_k\le m$, and it is zero when $n=1$. The set $(0,m]$ contains the sizes greater than $0$ and at most $m$, and $\delta_m$ is a number that depends only on $m$. The event $\{\exists r:X_r=0\}$ is eventual extinction, that is, some step $r$ has $X_r=0$. "For all large $n$" means for all $n$ beyond some index, and $X_n\to\infty$ means that the sizes tend to infinity.

**Theorem.** Let $\kappa_m(X_1,\dots,X_{n-1})$ be the number of earlier sizes that are at most $m$. If for every $m\ge1$ there is $\delta_m>0$ such that, for all $n$,

$$\mathbb P\bigl(\exists r:X_r=0\ \big|\ X_n\in(0,m],\ \kappa_m(X_1,\dots,X_{n-1})\bigr)\ge\delta_m,$$

then with probability one either $X_n\to\infty$ or $X_n=0$ for all large $n$.

## Expansion

Fix $m$ and consider the event that the population visits $(0,m]$ infinitely often without dying out. Each visit, whatever the number of previous visits, carries a conditional chance at least $\delta_m$ of eventual extinction. By a conditional Borel–Cantelli argument over successive visits, indexed through $\kappa_m$, infinitely many visits force extinction almost surely. Hence on survival the process eventually leaves $(0,m]$ for every $m$, i.e. $X_n\to\infty$. Conditioning only on $X_n\in(0,m]$ loses this, because the history can correlate the visits.

## Sources

- Mike Steel, "Reflections on the extinction-explosion dichotomy", arXiv (2014). Section 4, Theorem 3. <https://doi.org/10.48550/arXiv.1409.4713>. Published version: Theoretical Population Biology 101 (2015), 61–66, <https://doi.org/10.1016/j.tpb.2015.03.001>; the locator above refers to the arXiv version.
