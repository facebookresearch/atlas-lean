# West-Brown-Enquist quarter-power allometric scaling theorem

West, Brown and Enquist showed that a space-filling, self-similar vascular tree with size-invariant capillaries and area-preserving branching forces the number of capillaries, hence metabolic rate, to scale as body mass to the power $3/4$.

Let a vascular network have $N$ levels, each vessel splitting into $n\ge2$ daughters with radius and length ratios $\beta=n^{-1/2}$ (area preserving) and $\gamma=n^{-1/3}$ (space filling), let capillaries (level $N$) have radius and length independent of body mass $M$, let the blood volume $V_b=\sum_kn^k\pi r_k^2l_k$ be proportional to $M$, and let metabolic rate $B$ be proportional to the capillary number $N_c=n^N$.

**Theorem (West, Brown and Enquist, 1997).** Under the hypotheses above $V_b=\pi r_N^2l_N\,n^{4N/3}\sum_{k=0}^N n^{-k/3}$, so $N_c\propto M^{3/4}$ as $N\to\infty$ and

$$
B\propto M^{3/4},
$$

with aorta radius $r_0\propto M^{3/8}$. If in addition the flow per capillary is independent of $M$, the total flow is $Q_0\propto M^{3/4}$ and the circulation time $V_b/Q_0\propto M^{1/4}$. In the source, small vessels follow Poiseuille branching with $\beta=n^{-1/3}$, which leaves the leading exponent unchanged.

## Depends on

None.

## Proof depends on

- [Vessel resistance under Poiseuille's law scales as the inverse fourth power of the radius](../vessel-resistance-under-poiseuille-s-law.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Hierarchical self-similar branching network with fixed branching ratio, space-filling length ratios, area-preserving branching and invariant terminal units
2. Geometric-series summation of blood volume and the 3/4 exponent for the capillary number and metabolic rate
3. Circulation-time exponent under the additional hypothesis of invariant flow per capillary, and the source's Poiseuille regime for small vessels

## Sources

- [G. B. West, J. H. Brown and B. J. Enquist, *A general model for the origin of allometric scaling laws in biology*, Science 276 (1997), 122-126](https://doi.org/10.1126/science.276.5309.122)
