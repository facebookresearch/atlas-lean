# Partial absorption on a half-line keeps C

This page treats a searcher that diffuses on the positive real line toward a target at the origin that absorbs it only partially. It asks whether finite target reactivity changes the short-time decay of the absorption probability, and so the conditional first passage moments under fast gamma inactivation.

Let $X(t)$ be a pure diffusion with diffusivity $D > 0$ on the positive real line, with a target at the origin (a half-line target). The searcher starts at $X(0) = L > 0$, its distance from the target.

For a target with reactivity $\kappa > 0$, the absorption time is $\tau_\kappa = \inf\{t > 0 : \ell(t) > \xi_\kappa\}$. Here $\ell(t)$ is the local time of $X$ at the target, and $\xi_\kappa$ is an independent exponential random variable with rate $\kappa$. The survival probability $S(x,t) = \mathbb{P}(\tau_\kappa > t \mid X(0) = x)$ solves $\partial_t S = D\,\partial_x^2 S$ for $x > 0$ and $t > 0$, with the Robin condition $D\,\partial_x S = \kappa S$ at $x = 0$ and $S(x,0) = 1$. So $1 - S(L,t) = \mathbb{P}(\tau_\kappa \le t)$. The perfectly absorbing target is the case $\kappa = \infty$. Its boundary condition is the Dirichlet condition $S = 0$ at $x = 0$, and we write $S_\infty$ for its survival probability.

Let $\sigma$ be an independent gamma inactivation time with rate $\lambda > 0$ and shape $\beta > 0$, that is $\mathbb{P}(\sigma > t) = \Gamma(\beta,\lambda t)/\Gamma(\beta)$ for $t \ge 0$. Here $\Gamma(\beta,\Lambda) = \int_\Lambda^\infty x^{\beta-1}e^{-x}\,dx$ and $\Gamma(\beta) = \Gamma(\beta,0)$. Write $\mathbb{E}[\tau_\kappa^m \mid \tau_\kappa < \sigma] = \mathbb{E}[\tau_\kappa^m 1_{\tau_\kappa<\sigma}]/\mathbb{P}(\tau_\kappa<\sigma)$. Write $f \sim g$ when $f/g \to 1$.

**Theorem.** For one-dimensional diffusion with a half-line target, a partially absorbing target with finite reactivity $\kappa > 0$ leaves $C$ unchanged:
$$ \lim_{t\to0^+} t\ln\big(1 - S(L,t)\big) = \lim_{t\to0^+} t\ln\big(1 - S_\infty(L,t)\big) = -C, \qquad C = \frac{L^2}{4D} . $$
Combined with the conditional-moment asymptotics, for every $m \ge 1$
$$ \mathbb{E}\big[\tau_\kappa^m \,\big|\, \tau_\kappa < \sigma\big] \sim \Big(\frac{L}{2\sqrt{D\lambda}}\Big)^m \quad \text{as } \lambda \to \infty . $$

## Depends on

- [Conditional moments of a first passage time under fast gamma inactivation](conditional-moments-of-a-first-passage-time-under-fast-gamma-inactivation.md)

## Proof depends on

None.

## Expansion

For a partially absorbing half-line target, the explicit survival function involves $\mathrm{erfc}(L/\sqrt{4Dt})$ and an extra Robin term. Both share the same logarithmic short-time limit $-L^2/(4D)$. So searchers that succeed under fast inactivation are unaffected by finite target reactivity.

## Sources

- Sean D. Lawley, "The Effects of Fast Inactivation on Conditional First Passage Times of Mortal Diffusive Searchers", SIAM Journal on Applied Mathematics 81 (2021), 1–24, <https://doi.org/10.1137/20m1324818>. Published version of arXiv:2003.05515, cited next; locators there refer to the arXiv version.
- S. D. Lawley, "The effects of fast inactivation on conditional first passage times of mortal diffusive searchers", arXiv:2003.05515 (2020), Section 4 (example: partially absorbing targets, one-dimensional half-line case). <https://doi.org/10.48550/arXiv.2003.05515>
