# Lander–Kruglyak genome-wide linkage significance threshold theorem

This node covers E. S. Lander and L. Kruglyak's theorem (1995) deriving asymptotic genome-wide false-positive thresholds for dense-map multipoint genetic linkage scans. Under the null hypothesis of no linked trait locus, a standardized multipoint linkage test statistic $Z(t)$ indexed by genetic map position $t$ (in Morgans) across $C$ chromosomes of total genetic length $G$ converges, in the infinitely dense marker limit, to a stationary Gaussian Ornstein–Uhlenbeck process with autocorrelation $\operatorname{Cov}(Z(t), Z(t + \Delta)) = e^{-2\rho \Delta}$, where $\rho$ is the pedigree-specific crossover rate parameter (e.g., $\rho = 2$ for affected sib pairs, $\rho = 1$ for backcrosses). Using the upcrossing-rate formula for the supremum of an Ornstein–Uhlenbeck process, Lander and Kruglyak proved that the genome-wide probability that $\sup_t Z(t) \ge T$ is asymptotically approximated for large $T$ by

$$
\mu(T) = \bigl(C + 2\,\rho\, G\, T^2\bigr)\,\bar{\Phi}(T)
$$

(for one-sided $Z$-scores, where $\bar{\Phi}(T) = 1 - \Phi(T)$), yielding the standard genome-wide suggestive and significant LOD thresholds.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Convergence of the null multipoint identity-by-descent sharing / score process along a chromosome to a stationary Ornstein–Uhlenbeck process with correlation decay rate $2\rho$.
2. Derivation of the Rice / Pickands boundary-crossing formula for $\mathbb{P}(\sup_{t \in [0, L]} Z(t) \ge T)$ on a single chromosome of length $L$.
3. Union/Poisson-clumping assembly over $C$ independent chromosomes of total length $G$, yielding Lander and Kruglyak's exceedance formula $\mu(T) = (C + 2\rho G T^2)\bar{\Phi}(T)$ and corresponding LOD thresholds.

## Sources

- E. S. Lander and L. Kruglyak, "Genetic dissection of complex traits: guidelines for interpreting and reporting linkage results", *Nature Genetics* 11 (1995), 241–247.
- E. S. Lander and D. Botstein, "Mapping Mendelian factors underlying quantitative traits using RFLP linkage maps", *Genetics* 121 (1989), 185–199.
