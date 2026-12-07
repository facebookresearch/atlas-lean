# Almost-sure extinction of bounded populations

This page is about population processes whose sizes stay below a fixed ceiling. It asks whether a uniform positive chance of eventual extinction, given that the population is still alive, forces the population to die out.

Let $\mathbb P$ be a probability measure. Let $X_1,X_2,\dots$ be non-negative random variables (population sizes), where $X_n$ is the size at step $n$. They are **absorbing at $0$**: $X_n=0$ implies $X_k=0$ for all $k\ge n$. Let $M$ be a fixed upper bound on the sizes and let $\delta$ be a fixed number. The event $\{\exists r:X_r=0\}$ is eventual extinction, that is, some step $r$ has $X_r=0$.

**Corollary.** If $0\le X_n\le M$ and $\mathbb P(\exists r:X_r=0\mid X_n\ne0)\ge\delta>0$ for all $n$, then almost surely the population eventually becomes extinct.

## Expansion

Apply the key lemma for increasing events with $E_n=\{X_r=0\text{ for some }r\le n\}$. This gives the bounded-population corollary.

## Sources

- Mike Steel, "Reflections on the extinction-explosion dichotomy", arXiv (2014). Section 2, Corollary 2. <https://doi.org/10.48550/arXiv.1409.4713>. Published version: Theoretical Population Biology 101 (2015), 61–66, <https://doi.org/10.1016/j.tpb.2015.03.001>; the locator above refers to the arXiv version.
