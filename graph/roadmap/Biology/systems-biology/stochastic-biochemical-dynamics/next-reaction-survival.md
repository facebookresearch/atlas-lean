# Survival law for the next reaction time

In the stochastic mass-action model, fix an initial vector $x$ of nonnegative integer counts for a finite nonempty set of species. Let $a_j(x)$ be the finite nonnegative propensity of channel $j$, where $1\le j\le M$ and $M$ is a positive integer. Write $a_0(x)=\sum_{j=1}^M a_j(x)$ and assume $a_0(x)>0$. Represent future firings by a possibly empty, finite or infinite sequence of positive times in nondecreasing order, each labeled by its channel; coincident times count as separate firings. Let $T$ be the first firing time, or $+\infty$ if there is no firing. Assume that, for each $s\ge0$ with $\mathbb P(T>s)>0$, conditional on $T>s$, the probability of exactly one firing in $(s,s+h]$, with label $j$, is $a_j(x)h+o(h)$ for each $j$, and the probability of two or more firings in that interval is $o(h)$. Each error divided by $h$ tends to zero as $h\downarrow0$, uniformly over such $s$ in any bounded interval. Then $\mathbb P(T>t)=\exp(-a_0(x)t)$ for every $t\ge0$.

## Depends on

- [Gillespie propensities and the mass-action Markov chain of a reaction network](remaining-clauses-of-stochastic-chemical-reaction-networks.md)
- [Stochastic mass-action propensity](../stochastic-mass-action-metabolic-control-and-flu/propensity.md)

## Proof depends on

None.

## Sources

- D. T. Gillespie, "Exact Stochastic Simulation of Coupled Chemical Reactions", The Journal of Physical Chemistry 81(25), 2340–2361 (1977), published version, Section III.B, equations (16)–(17c), p. 2344. https://www.cl.cam.ac.uk/teaching/2425/Bioinfo/papers/DanielGillespie1.pdf
