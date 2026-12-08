# Curie–Weiss Hamiltonian, partition function, and Gibbs measure

For $N \ge 1$ Ising spins $\sigma \in \{-1, +1\}^N$ at inverse temperature $\beta > 0$, the zero-field Curie–Weiss Hamiltonian is $H_N(\sigma) = -\frac{1}{2N}(\sum_{i=1}^N \sigma_i)^2$, defining the normalized partition function $\widetilde{Z}_N(\beta)$ and Gibbs law.

Let $N \ge 1$ be a positive integer and let $\Omega_N = \{-1, +1\}^N$ be the configuration space of $N$ Ising spins. For $\sigma = (\sigma_1, \dots, \sigma_N) \in \Omega_N$, define the empirical magnetization and zero-field Curie–Weiss Hamiltonian by

$$
m_N(\sigma) = \frac{1}{N} \sum_{i=1}^{N} \sigma_i \in \Big\{-1, -1 + \frac{2}{N}, \dots, 1\Big\},
\qquad
H_N(\sigma) = -\frac{1}{2N} \Big(\sum_{i=1}^{N} \sigma_i\Big)^2 = -\frac{N}{2}\, m_N(\sigma)^2.
$$

For inverse temperature $\beta > 0$, let $\nu_N$ denote the uniform probability measure on $\Omega_N$ (weight $2^{-N}$ per configuration). The counting-measure partition function $Z_N(\beta)$, the normalized partition function $\widetilde{Z}_N(\beta)$, and the normalized finite-volume pressure $p_N(\beta)$ are

$$
Z_N(\beta) = \sum_{\sigma \in \Omega_N} e^{-\beta H_N(\sigma)},
\qquad
\widetilde{Z}_N(\beta) = 2^{-N} Z_N(\beta) = \int_{\Omega_N} e^{\frac{\beta N}{2} m_N(\sigma)^2}\, d\nu_N(\sigma),
$$

$$
p_N(\beta) = \frac{1}{N} \log \widetilde{Z}_N(\beta) = \frac{1}{N} \log Z_N(\beta) - \log 2.
$$

The finite-volume Curie–Weiss Gibbs probability measure $\mu_{\beta,N}$ on $\Omega_N$ assigns configuration $\sigma$ the probability

$$
\mu_{\beta,N}(\sigma) = \frac{e^{-\beta H_N(\sigma)}}{Z_N(\beta)} = \frac{2^{-N} e^{\frac{\beta N}{2} m_N(\sigma)^2}}{\widetilde{Z}_N(\beta)},
$$

with expectation denoted $\mathbb{E}_{\beta,N}[\cdot]$.

**Convention note.** Using the normalized uniform reference measure $\nu_N$ sets $p_N(0) = 0$ and matches the Cramér rate function $I(m) = \frac{1+m}{2}\log(1+m) + \frac{1-m}{2}\log(1-m)$ with $I(0) = 0$; the counting-measure pressure $N^{-1} \log Z_N(\beta)$ differs by the exact constant $+\log 2$ at every $N$ and $\beta$.

## Expansion

Statement prerequisites:

- [Partition function of a finite system](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md): canonical partition function $Z_N(\beta) = \sum_\sigma e^{-\beta H_N(\sigma)}$ of a finite system

Proof prerequisites:

- [Partition function of a finite system](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md): positivity and normalization of the finite canonical partition function

## Background

- [Curie–Weiss mean-field magnet](../../spin-models/curie-weiss-mean-field-magnet.md): overview theorem for the Curie–Weiss magnet with general coupling $J$ and field $h$

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 2, Definition 2.1, [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
- R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Springer, 1985, Chapter IV, §IV.4, [doi:10.1007/978-1-4613-8533-2](https://doi.org/10.1007/978-1-4613-8533-2).
