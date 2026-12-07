# Dyson's hierarchical spin model and exact block-spin recursion

Dyson's hierarchical model groups spins on $\{1, \dots, 2^n\}$ into nested dyadic blocks with coupling decay parameter $c \in (1, 2)$, reducing the Kadanoff block-spin map to an exact one-variable nonlinear integral recursion on single-spin densities.

Fix a parameter $c \in (1, 2)$ (corresponding via $c = 2^{1 - 2/d}$ to an effective spatial dimension $d = 2 / (1 - \log_2 c) > 2$; equivalently $c = 2^{2 - 2\sigma}$ for a long-range pair-decay exponent $\frac{1}{2} < \sigma < 1$ mimicking $J(r) \sim r^{-2\sigma}$, where $c = \sqrt{2}$ corresponds to the upper critical dimension $d = 4$). For $n \ge 0$, partition $\Lambda_n = \{1, 2, \dots, 2^n\}$ into nested dyadic blocks $B_{k, j} = \{(j - 1) 2^k + 1, \dots, j 2^k\}$ ($1 \le k \le n$, $1 \le j \le 2^{n - k}$).

Given a reference single-spin probability measure $\rho_0$ on $\mathbb{R}$ (such as $\frac{1}{2}(\delta_{-1} + \delta_{+1})$ or a $\phi^4$ measure $\propto e^{-u s^4 - r s^2} ds$), the finite-volume *Dyson hierarchical Hamiltonian* on $\sigma \in \mathbb{R}^{\Lambda_n}$ is

$$
H_n(\sigma) = -\frac{1}{2} \sum_{k=1}^{n} \frac{c^k}{2^{2k}} \sum_{j=1}^{2^{n-k}} \Big(\sum_{i \in B_{k, j}} \sigma_i\Big)^2.
$$

Because spins in the two halves $B_{n-1, 1}$ and $B_{n-1, 2}$ interact at level $n$ solely through their block sums, the normalized rescaled block-spin density $f_n(x)$ of $c^{n/2} 2^{-n} \sum_{i \in \Lambda_n} \sigma_i$ satisfies the exact *hierarchical renormalization-group recursion*

$$
(\mathcal{R}_c f)(x) = \frac{1}{Z(f)}\, e^{\beta x^2 / 2} \int_{-\infty}^{\infty} f\Big(\frac{x}{\sqrt{c}} + y\Big)\, f\Big(\frac{x}{\sqrt{c}} - y\Big)\, dy,
$$

where $Z(f) > 0$ normalizes $\mathcal{R}_c f$ to a probability density. The hierarchical model thus provides an exact, self-contained functional renormalization-group operator with no truncation error.

## Depends on

- [Kadanoff block-spin renormalization-group transformation](kadanoff-block-spin-renormalization-map.md): Kadanoff block-spin renormalization-group framework

## Proof depends on

- [Kadanoff block-spin renormalization-group transformation](kadanoff-block-spin-renormalization-map.md): dyadic block-sum factorization of the partition function

## Sources

- F. J. Dyson, "Existence of a phase-transition in a one-dimensional Ising ferromagnet", *Communications in Mathematical Physics* 12 (1969), 91–107, §2, [doi:10.1007/BF01645907](https://doi.org/10.1007/BF01645907).
- P. M. Bleher and Ya. G. Sinai, "Investigation of the critical point in models of the type of Dyson's hierarchical models", *Communications in Mathematical Physics* 33 (1973), 23–42, §1, [doi:10.1007/BF01645604](https://doi.org/10.1007/BF01645604).
