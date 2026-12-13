# Felsenstein's pain in the torus

This node covers the clumping problem that J. Felsenstein (1975) pointed out, in a short modelling paper, for continuous-space population models with independent reproduction and local dispersal, together with the rigorous dimension dichotomy for critical branching populations later proved by O. Kallenberg (1977) and D. A. Dawson (1977). Consider the discrete-generation branching random walk on $\mathbb{R}^d$ whose generation-$0$ individuals form a homogeneous Poisson field of intensity $\lambda > 0$, in which every individual independently has a $\mathrm{Poisson}(1)$ number of offspring (critical branching), each displaced from its parent by an independent centred Gaussian vector with covariance $\sigma^2 I$ and dispersion $\sigma > 0$. Let $N_t(A)$ be the number of generation-$t$ individuals in a bounded Borel set $A$ of volume $|A|$, and let $g_v(z) = (2\pi v)^{-d/2} e^{-|z|^2/(2v)}$. The mean density stays constant, $\mathbb{E}\,N_t(A) = \lambda |A|$, but the population becomes increasingly clumped. A second-moment computation for this Poisson cluster field (two generation-$t$ individuals whose most recent common ancestor lived $k$ generations earlier are separated by a centred Gaussian vector with covariance $2k\sigma^2 I$) gives

$$
\operatorname{Var} N_t(A) = \lambda |A| + \lambda \sum_{k=1}^{t} \iint_{A \times A} g_{2k\sigma^2}(x - y)\,dx\,dy .
$$

1. *Clumping in $d \le 2$.* As $t \to \infty$, $\operatorname{Var} N_t(A) \sim \lambda |A|^2 \sqrt{t} / (\sigma\sqrt{\pi})$ for $d = 1$ and $\operatorname{Var} N_t(A) \sim \lambda |A|^2 \log t / (4\pi\sigma^2)$ for $d = 2$, while $\operatorname{Var} N_t(A)$ stays bounded in $t$ for $d \ge 3$.
2. *Dimension dichotomy* (Kallenberg 1977, for critical cluster fields; Dawson 1977 for the analogous critical measure diffusion, super-Brownian motion): for $d \le 2$ the population goes locally extinct, $\mathbb{P}(N_t(A) \ne 0) \to 0$, so on $\mathbb{R}^d$ with $d \le 2$ and $\sigma > 0$ independent reproduction and Gaussian dispersal from a Poisson start produce no nontrivial stationary, spatially homogeneous population; for $d \ge 3$ the population converges to a nontrivial equilibrium.
3. *Finite populations, in every dimension.* The family of each individual is a critical Galton–Watson process with $\mathrm{Poisson}(1)$ offspring and dies out almost surely. Hence a finite population, such as one on a flat torus $\mathbb{T}^d$, becomes extinct almost surely for every $d$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Discrete-generation branching random walk on $\mathbb{R}^d$ and $\mathbb{T}^d$ with $\mathrm{Poisson}(1)$ offspring and Gaussian dispersal kernel of covariance $\sigma^2 I$, started from a homogeneous Poisson field.
2. Exact computation of the mean and variance of the counts $N_t(A)$ in a bounded set $A$ at generation $t$, and their asymptotics: growth like $\sqrt{t}$ for $d = 1$ and like $\log t$ for $d = 2$, boundedness for $d \ge 3$.
3. Local extinction for $d \le 2$ (Kallenberg's stability criterion for critical cluster fields) and almost-sure extinction of every finite critical family, hence of every finite population, on the torus $\mathbb{T}^d$ in every dimension.

## Sources

- J. Felsenstein, "A pain in the torus: some difficulties with models of isolation by distance", *The American Naturalist* 109 (1975), 359–368.
- O. Kallenberg, "Stability of critical cluster fields", *Mathematische Nachrichten* 77 (1977), 7–43.
- D. A. Dawson, "The critical measure diffusion process", *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 40 (1977), 125–145.
