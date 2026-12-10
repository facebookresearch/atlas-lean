# Convergence in probability to zero or infinity

This page is about population processes that can grow without bound. It asks what follows when the chance of eventual extinction is bounded below given only that the current size is positive and small, with no condition on the earlier history.

Let $\mathbb P$ be a probability measure. Let $X_1,X_2,\dots$ be non-negative random variables (population sizes), where $X_n$ is the size at step $n$. They are **absorbing at $0$**: $X_n=0$ implies $X_k=0$ for all $k\ge n$. For a positive integer $m$, $(0,m]$ is the set of sizes greater than $0$ and at most $m$, and $\delta_m$ is a number that depends only on $m$. The event $\{\exists r:X_r=0\}$ is eventual extinction, that is, some step $r$ has $X_r=0$.

**Proposition.** If for every $m\ge1$ there is $\delta_m>0$ with

$$\mathbb P\bigl(\exists r:X_r=0\ \big|\ X_n\in(0,m]\bigr)\ge\delta_m\quad\text{for all }n,$$

then $\mathbb P(X_n=0\ \text{or}\ X_n>m)\to1$ for every $m$; that is, $X_n\to\{0,\infty\}$ in probability.

## Sources

- Mike Steel, "Reflections on the extinction-explosion dichotomy", arXiv (2014). Section 3, Proposition 2. <https://doi.org/10.48550/arXiv.1409.4713>. Published version: Theoretical Population Biology 101 (2015), 61–66, <https://doi.org/10.1016/j.tpb.2015.03.001>; the locator above refers to the arXiv version.
