# Partial absorption at hyperspheres keeps C

This page treats a searcher that diffuses in a bounded domain of $\mathbb{R}^d$ toward hyperspherical targets that absorb it only partially. It asks whether finite target reactivity changes the short-time decay of the absorption probability, and so the conditional first passage moments under fast gamma inactivation.

Let $X(t)$ be a pure diffusion with diffusivity $D > 0$ in a smooth bounded domain of $\mathbb{R}^d$. Let the target $U_{\mathrm T}$ be a finite disjoint union of hyperspheres. Assume the initial distribution has compact support $U_0$ disjoint from the target.

For a perfectly absorbing target, let $\tau = \inf\{t > 0 : X(t) \in U_{\mathrm T}\}$ be the first passage time. For a partially absorbing target with reactivity $\kappa > 0$, the absorption time is $\tau_\kappa = \inf\{t > 0 : \ell(t) > \xi_\kappa\}$. Here $\ell(t)$ is the local time of $X$ on $U_{\mathrm T}$, and $\xi_\kappa$ is an independent exponential random variable with rate $\kappa$. Equivalently, the survival probability $\mathbb{P}(\tau_\kappa > t \mid X(0) = x)$ solves the backward Kolmogorov equation with a Robin boundary condition on the target that involves $\kappa$. The perfectly absorbing case is $\kappa = \infty$.

Let $\sigma$ be an independent gamma inactivation time with rate $\lambda > 0$ and shape $\beta > 0$, that is $\mathbb{P}(\sigma > t) = \Gamma(\beta,\lambda t)/\Gamma(\beta)$ for $t \ge 0$. Here $\Gamma(\beta,\Lambda) = \int_\Lambda^\infty x^{\beta-1}e^{-x}\,dx$ and $\Gamma(\beta) = \Gamma(\beta,0)$. Write $\mathbb{E}[Y^m \mid Y < \sigma] = \mathbb{E}[Y^m 1_{Y<\sigma}]/\mathbb{P}(Y<\sigma)$ for a random time $Y$. Write $f \sim g$ when $f/g \to 1$.

**Theorem.** For pure diffusion in a smooth bounded domain of $\mathbb{R}^d$ whose target is a finite disjoint union of hyperspheres, a partially absorbing target with finite reactivity $\kappa > 0$ leaves the short-time constant $C$ unchanged:

$$ \lim_{t\to0^+} t\ln\mathbb{P}(\tau_\kappa\le t) = \lim_{t\to0^+} t\ln\mathbb{P}(\tau\le t) = -C . $$

Combined with the conditional-moment asymptotics, for every $m \ge 1$ the conditional moments $\mathbb{E}[\tau_\kappa^m \mid \tau_\kappa < \sigma]$ have the same asymptotics as $\lambda \to \infty$ as the moments $\mathbb{E}[\tau^m \mid \tau < \sigma]$ for the perfectly absorbing target.

## Depends on

- [Conditional moments of a first passage time under fast gamma inactivation](conditional-moments-of-a-first-passage-time-under-fast-gamma-inactivation.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Searchers that succeed under fast inactivation are unaffected by finite target reactivity (Section 4.4). If searchers can start arbitrarily close to the target, the short-time condition may fail, and the first passage time distribution may instead decay algebraically, $\mathbb{P}(\tau\le t)\sim At^p$ (Section 5.2).

## Sources

- Sean D. Lawley, "The Effects of Fast Inactivation on Conditional First Passage Times of Mortal Diffusive Searchers", SIAM Journal on Applied Mathematics 81 (2021), 1–24, <https://doi.org/10.1137/20m1324818>. Published version of arXiv:2003.05515, cited next; locators there refer to the arXiv version.
- S. D. Lawley, "The effects of fast inactivation on conditional first passage times of mortal diffusive searchers", arXiv:2003.05515 (2020), Section 4 (example: partially absorbing targets, smooth bounded domain with hyperspherical targets), Section 5.2 (other initial conditions). <https://doi.org/10.48550/arXiv.2003.05515>
