# Moran's non-existence of an adaptive topography theorem

This node covers P. A. P. Moran's theorem (1964) showing that Wright's adaptive topography (monotonic increase of mean population fitness $\bar{w}$) fails under two-locus diploid viability selection with recombination. Consider a randomly mating infinite diploid population at two biallelic loci with gamete frequencies $x = (x_1, x_2, x_3, x_4) \in \Delta^3$, symmetric nonnegative viability matrix $W = (w_{ij})$, recombination fraction $r \in (0, 1/2]$, linkage disequilibrium $D = x_1 x_4 - x_2 x_3$, and discrete-time recursion

$$
x_i' = \frac{x_i (Wx)_i - \varepsilon_i\, r\, w_{14}\, D}{\bar{w}(x)}, \qquad \bar{w}(x) = x^{\mathsf T} W x,
$$

where $\varepsilon_1 = \varepsilon_4 = +1$ and $\varepsilon_2 = \varepsilon_3 = -1$ (for cis/trans heterozygote viability $w_{14} = w_{23}$). Moran constructed explicit viability matrices $W$ and recombination rates $r > 0$ for which $\bar{w}(x') < \bar{w}(x)$ along trajectories, and for which stable internal equilibria do not coincide with local maxima of $\bar{w}$ on $\Delta^3$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the discrete-time two-locus diploid viability-and-recombination recursion on $\Delta^3$, its mean fitness $\bar{w}(x) = x^{\mathsf T} W x$, and linkage disequilibrium $D(x)$.
2. Explicit construction of Moran's counterexample viability matrix $W$, recombination rate $r \in (0, 1/2]$, and state $x \in \Delta^3$ verifying $\bar{w}(x') < \bar{w}(x)$.
3. Proof that an asymptotically stable internal polymorphism need not be a local maximum of $\bar{w}$ whenever $r > 0$ and epistasis is non-additive.

## Sources

- P. A. P. Moran, "On the nonexistence of adaptive topographies", *Annals of Human Genetics* 27 (1964), 383–393.
- R. Bürger, *The Mathematical Theory of Selection, Recombination, and Mutation*, Wiley, Chichester, 2000, Chapter II.
