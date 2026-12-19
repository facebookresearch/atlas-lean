# Fixed-radius missing mass of a sample

**Definition (Hanneke–Kontorovich–Sabato–Weiss, (3.6)).** Let $(\mathcal X,\rho)$ be a metric space with Borel probability measure $\mu$, let $x_1,\ldots,x_n\in\mathcal X$ be the feature points of a sample, and fix $\gamma>0$. With $B_\gamma(x)=\{z\in\mathcal X:\rho(z,x)<\gamma\}$, the $\gamma$-missing mass of the sample is

$$
\mu\left(\mathcal X\setminus\bigcup_{i=1}^{n}B_\gamma(x_i)\right).
$$

It measures the probability mass not covered by the sample's open balls of radius $\gamma$. The fixed-scale analysis of OptiNet treats leaving too much mass uncovered and using too many observations in the compression as separate events.

## Sources

- S. Hanneke, A. Kontorovich, S. Sabato and R. Weiss, *Universal Bayes consistency in metric spaces*, Annals of Statistics 49(4) (2021), §3, p. 2136, (3.6) (definition), and p. 2137, (3.7) (separate missing-mass and compression-size events). <https://doi.org/10.1214/20-AOS2029>
