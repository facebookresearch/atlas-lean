# Lander–Kruglyak genome-wide linkage significance thresholds from the exceedance approximation

This node covers the large-threshold approximation to the genome-wide false-positive rate of a dense-map linkage scan, due to E. S. Lander and D. Botstein (1989) and E. Feingold, P. O. Brown and D. Siegmund (1993), which E. S. Lander and L. Kruglyak (1995) applied to set the standard suggestive and significant LOD thresholds. Under the null hypothesis of no linked trait locus, a standardized multipoint linkage test statistic $Z(t)$ indexed by genetic map position $t$ (in Morgans) across $C$ chromosomes of total genetic length $G$ is approximated, for a dense map and many pedigrees, by a stationary Gaussian Ornstein–Uhlenbeck process with autocorrelation $\operatorname{Cov}(Z(t), Z(t + \Delta)) = e^{-2\rho |\Delta|}$, where $\rho$ is the pedigree-specific crossover rate parameter (e.g., $\rho = 2$ for affected sib pairs, $\rho = 1$ for backcrosses). From the boundary-crossing rate of such a process, the genome-wide probability that $\sup_t Z(t) \ge T$ is approximately, for large $T$,

$$
\mu(T) = \bigl(C + 2\,\rho\, G\, T^2\bigr)\,\bar{\Phi}(T)
$$

(for one-sided $Z$-scores, where $\bar{\Phi}(T) = 1 - \Phi(T)$). This is an asymptotic approximation, not an exact formula; Lander and Kruglyak used it to translate genome-wide false-positive rates into suggestive and significant LOD thresholds.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Convergence of the null multipoint identity-by-descent sharing / score process along a chromosome to a stationary Ornstein–Uhlenbeck process with correlation decay rate $2\rho$.
2. Derivation of the Rice / Pickands boundary-crossing approximation for $\mathbb{P}(\sup_{t \in [0, L]} Z(t) \ge T)$ on a single chromosome of length $L$.
3. Union/Poisson-clumping assembly over $C$ independent chromosomes of total length $G$, yielding the exceedance approximation $\mu(T) = (C + 2\rho G T^2)\bar{\Phi}(T)$ of Lander–Botstein and Feingold–Brown–Siegmund, and the LOD thresholds Lander and Kruglyak derive from it.

## Sources

- E. S. Lander and L. Kruglyak, "Genetic dissection of complex traits: guidelines for interpreting and reporting linkage results", *Nature Genetics* 11 (1995), 241–247.
- E. S. Lander and D. Botstein, "Mapping Mendelian factors underlying quantitative traits using RFLP linkage maps", *Genetics* 121 (1989), 185–199.
- E. Feingold, P. O. Brown and D. Siegmund, "Gaussian models for genetic linkage analysis using complete high-resolution maps of identity by descent", *American Journal of Human Genetics* 53 (1993), 234–251.
