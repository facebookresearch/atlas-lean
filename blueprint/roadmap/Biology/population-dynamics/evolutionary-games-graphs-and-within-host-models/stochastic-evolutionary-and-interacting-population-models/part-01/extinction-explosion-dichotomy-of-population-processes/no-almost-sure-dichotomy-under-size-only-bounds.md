# No almost-sure dichotomy under size-only bounds

This page asks a question about population processes whose extinction chances are bounded below given only the current size. Can their convergence in probability to zero or infinity be upgraded to the almost-sure extinction–explosion dichotomy?

Let $\mathbb P$ be a probability measure. Let $X_1,X_2,\dots$ be non-negative random variables (population sizes), where $X_n$ is the size at step $n$. They are **absorbing at $0$**: $X_n=0$ implies $X_k=0$ for all $k\ge n$. For a positive integer $m$, $(0,m]$ is the set of sizes greater than $0$ and at most $m$. The event $\{\exists r:X_r=0\}$ is eventual extinction. The hypothesis is that for every $m\ge1$ there is a number $\delta_m>0$ with

$$\mathbb P\bigl(\exists r:X_r=0\ \big|\ X_n\in(0,m]\bigr)\ge\delta_m\quad\text{for all }n.$$

Here "$X_n\to\{0,\infty\}$ in probability" means that $\mathbb P(X_n=0\ \text{or}\ X_n>m)\to1$ as $n\to\infty$ for every $m$. "$X_n$ converges almost surely to $0$ or $\infty$" means that, with probability one, either $X_n\to\infty$ or $X_n=0$ for all $n$ beyond some index.

**Proposition.** Under this hypothesis, take as conclusion that $X_n\to\{0,\infty\}$ in probability. This conclusion cannot be strengthened to almost-sure convergence: an explicit example satisfies the hypothesis but does not converge almost surely to $0$ or $\infty$.

## Expansion

Conditioning only on $X_n\in(0,m]$ loses the almost-sure conclusion, because the history can correlate the visits of the process to $(0,m]$. The example accompanying the proposition shows the gap is real.

## Sources

- Mike Steel, "Reflections on the extinction-explosion dichotomy", arXiv (2014). Section 3, Example 2 and Appendix. <https://doi.org/10.48550/arXiv.1409.4713>. Published version: Theoretical Population Biology 101 (2015), 61–66, <https://doi.org/10.1016/j.tpb.2015.03.001>; the locator above refers to the arXiv version.
