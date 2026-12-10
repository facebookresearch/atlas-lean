# Unit reproduction number and gamma closed form

This page asks how many units one infectious unit is expected to infect early in an outbreak. The units (farms) sit at known locations, transmission between them is set by a distance-dependent transmission kernel, and the infectious period is random and may be gamma distributed.

Let units (farms) sit at points $x_1, \dots, x_n \in \mathbb{R}^2$ with distances $r_{ij} = |x_i - x_j|$, and let $h : [0, \infty) \to [0, \infty)$ be a transmission kernel, the hazard per unit time with which an infectious unit infects a susceptible unit at distance $r$. If unit $i$ is infectious for a (random) time $T_i$, the probability that it infects unit $j$ is

$$p(r_{ij}; T_i) \;=\; 1 - e^{-h(r_{ij})\, T_i} .$$

The unit-level reproduction number $R_i$ of unit $i$ is the expected number of units that $i$ infects in the early phase of an outbreak. Here $\mathbb{E}$ is the expectation over the infectious period $T_i$, and $\sum_{j \ne i}$ (also written $\sum_j$) runs over all units $j$ other than $i$.

**Theorem.** In the early phase of an outbreak, when depletion of susceptibles is negligible, the unit-level reproduction number is $R_i = \sum_{j \ne i} \mathbb{E}\bigl[1 - e^{-h(r_{ij}) T_i}\bigr]$. If $T_i$ is gamma distributed with mean $\bar T$ and shape $c > 0$ (scale $\bar T/c$), then

$$R_i \;=\; \sum_{j \ne i} \Bigl[1 - \Bigl(1 + \frac{h(r_{ij})\,\bar T}{c}\Bigr)^{-c}\Bigr],$$

which reduces to $\sum_j (1 - e^{-h(r_{ij})\bar T})$ for a fixed infectious period ($c \to \infty$) and to $\sum_j h(r_{ij})\bar T/(1 + h(r_{ij})\bar T)$ for an exponential one ($c = 1$).

## Expansion

Each susceptible unit $j$ escapes infection from $i$ with probability $e^{-h(r_{ij})T_i}$ given $T_i$, so the expected number of units infected by $i$ is the sum of the infection probabilities, averaged over $T_i$. For gamma $T$, $\mathbb{E}[e^{-sT}] = (1 + s\bar T/c)^{-c}$, which gives the gamma closed form; the limits follow from $(1 + x/c)^{-c} \to e^{-x}$ and direct substitution of $c = 1$. When unit locations form an (inhomogeneous) Poisson process, the offspring number is itself Poisson with mean $R_i$. Applied to the 2003 H7N7 highly pathogenic avian influenza epidemic among Dutch poultry farms, with $\bar T = 7.47$ days and $c = 11.1$, mapping $R_i > 1$ farm by farm identified high-risk areas that contained most of the farms actually infected.

## Sources

- G. J. Boender, T. J. Hagenaars, A. Bouma, G. Nodelijk, A. R. W. Elbers, M. C. M. de Jong, M. van Boven, "Risk maps for the spread of highly pathogenic avian influenza in poultry", *PLoS Computational Biology* 3(4) (2007) e71, Methods, "Modelling Approach and Reproduction Numbers", Equations 4–5, <https://doi.org/10.1371/journal.pcbi.0030071> (PMC1853123).
