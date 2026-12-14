# Felsenstein's pain in the torus

This node covers the clumping problem that J. Felsenstein (1975) pointed out, in a short modelling paper, for continuous-space population models with independent reproduction and local dispersal, together with the rigorous dimension dichotomy for critical branching populations later proved by O. Kallenberg (1977) and D. A. Dawson (1977). Consider the discrete-generation branching random walk on $\mathbb{R}^d$ whose generation-$0$ individuals form a homogeneous Poisson field of intensity $\lambda > 0$, in which every individual independently has a $\mathrm{Poisson}(1)$ number of offspring (critical branching), each displaced from its parent by an independent centred Gaussian vector with covariance $\sigma^2 I$ and dispersion $\sigma > 0$. Let $N_t(A)$ be the number of generation-$t$ individuals in a bounded Borel set $A$ of volume $|A|$. While the mean density remains constant, $\mathbb{E}\,N_t(A) = \lambda |A|$, independent reproduction with local dispersal produces spatial clumping whose large-time behaviour splits by dimension:

1. *Dimension dichotomy* (Kallenberg 1977, for critical cluster fields; Dawson 1977 for the analogous critical measure diffusion, super-Brownian motion): for $d \le 2$ the population goes locally extinct, $\mathbb{P}(N_t(A) \ne 0) \to 0$, so on $\mathbb{R}^d$ with $d \le 2$ and $\sigma > 0$ independent reproduction and Gaussian dispersal from a Poisson start produce no nontrivial stationary, spatially homogeneous population; for $d \ge 3$ the population converges to a nontrivial equilibrium.
2. *Finite populations, in every dimension* (Athreya and Ney 1972, Chapter I, §5): the family of each individual is a critical Galton–Watson process with $\mathrm{Poisson}(1)$ offspring and dies out almost surely. Hence a finite population, such as one on a flat torus $\mathbb{T}^d$, becomes extinct almost surely for every $d$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Discrete-generation branching random walk on $\mathbb{R}^d$ and $\mathbb{T}^d$ with $\mathrm{Poisson}(1)$ offspring and Gaussian dispersal kernel of covariance $\sigma^2 I$, started from a homogeneous Poisson field, and preservation of the mean density $\mathbb{E}\,N_t(A) = \lambda |A|$.
2. Local extinction for $d \le 2$ versus convergence to a nontrivial stationary law for $d \ge 3$ (Kallenberg's stability criterion for critical cluster fields and Dawson's critical measure diffusion).
3. Almost-sure extinction of every critical Galton–Watson family, hence of every finite population on the torus $\mathbb{T}^d$ in every dimension (Athreya and Ney 1972, Chapter I, §5).

## Sources

- J. Felsenstein, "A pain in the torus: some difficulties with models of isolation by distance", *The American Naturalist* 109 (1975), 359–368.
- O. Kallenberg, "Stability of critical cluster fields", *Mathematische Nachrichten* 77 (1977), 7–43.
- D. A. Dawson, "The critical measure diffusion process", *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 40 (1977), 125–145.
- K. B. Athreya and P. E. Ney, *Branching Processes*, Springer-Verlag, Berlin, 1972, Chapter I, §5.
