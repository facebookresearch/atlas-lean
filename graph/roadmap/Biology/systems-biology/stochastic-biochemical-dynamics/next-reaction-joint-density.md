# Joint density of the next reaction time and channel

In the stochastic mass-action model, fix an initial vector $x$ of nonnegative integer counts for a finite nonempty set of species. Let $a_j(x)$ be the finite nonnegative propensity of channel $j$, where $1\le j\le M$ and $M$ is a positive integer. Write $a_0(x)=\sum_{j=1}^M a_j(x)$ and assume $a_0(x)>0$. Represent future firings by a possibly empty, finite or infinite sequence of positive times in nondecreasing order, each labeled by its channel; coincident times count as separate firings. Let $T$ be the first firing time, or $+\infty$ if there is no firing. Assume that, for each $s\ge0$ with $\mathbb P(T>s)>0$, conditional on $T>s$, the probability of exactly one firing in $(s,s+h]$, with label $j$, is $a_j(x)h+o(h)$ for each $j$, and the probability of two or more firings in that interval is $o(h)$. Each error divided by $h$ tends to zero as $h\downarrow0$, uniformly over such $s$ in any bounded interval. Almost surely, $0<T<\infty$ and exactly one firing occurs at $T$. Let $J$ be its channel index, taking $J=1$ on the probability-zero exceptional event. With respect to Lebesgue measure in time and counting measure on $\{1,\ldots,M\}$, the joint law of $(T,J)$ has density $a_j(x)\exp(-a_0(x)t)$ for $t>0$ and $1\le j\le M$, and zero density for $t\le0$.

## Depends on

- [Gillespie propensities and the mass-action Markov chain of a reaction network](remaining-clauses-of-stochastic-chemical-reaction-networks.md)
- [Stochastic mass-action propensity](../stochastic-mass-action-metabolic-control-and-flu/propensity.md)

## Proof depends on

- [Survival law for the next reaction time](next-reaction-survival.md)

## Sources

- D. T. Gillespie, "Exact Stochastic Simulation of Coupled Chemical Reactions", The Journal of Physical Chemistry 81(25), 2340–2361 (1977), published version, Section III.B, equations (14) and (16)–(19b), p. 2344. https://www.cl.cam.ac.uk/teaching/2425/Bioinfo/papers/DanielGillespie1.pdf
