# Pure diffusion: Euclidean short-time constant

This page treats a searcher performing pure diffusion in $\mathbb{R}^d$. It asks how fast the probability of reaching a target vanishes at short times. It also asks what this gives for the moments of the first passage time when the searcher must reach the target before a fast gamma-distributed inactivation time.

Let $X(t)$ be a diffusive searcher in $\mathbb{R}^d$ performing pure diffusion with diffusivity $D > 0$. Let $\tau = \inf\{t > 0 : X(t) \in U_{\mathrm T}\}$ be its first passage time to a target $U_{\mathrm T} \subset \mathbb{R}^d$ that is the closure of its interior. Assume the initial distribution has compact support $U_0$ disjoint from the target. Let $\sigma$ be an independent gamma inactivation time with rate $\lambda > 0$ and shape $\beta > 0$, that is $\mathbb{P}(\sigma > t) = \Gamma(\beta,\lambda t)/\Gamma(\beta)$ for $t \ge 0$. Here $\Gamma(\beta,\Lambda) = \int_\Lambda^\infty x^{\beta-1}e^{-x}\,dx$ and $\Gamma(\beta) = \Gamma(\beta,0)$. Write $\mathbb{E}[\tau^m \mid \tau < \sigma] = \mathbb{E}[\tau^m 1_{\tau<\sigma}]/\mathbb{P}(\tau<\sigma)$. Write $f \sim g$ when $f/g \to 1$.

**Theorem.** The short-time condition $\lim_{t\to 0^+} t\ln\mathbb{P}(\tau\le t) = -C$ holds with

$$ C = \frac{L^2}{4D} , $$

where, for pure diffusion in $\mathbb{R}^d$: $L$ is the Euclidean distance from $U_0$ to $U_{\mathrm T}$, $L = \inf_{x_0 \in U_0,\, x \in U_{\mathrm T}} \|x_0 - x\| > 0$. Combined with the conditional-moment asymptotics, for every $m \ge 1$

$$ \mathbb{E}\big[\tau^m \,\big|\, \tau < \sigma\big] \sim \Big(\frac{L}{2\sqrt{D\lambda}}\Big)^m \quad \text{as } \lambda \to \infty . $$

## Depends on

- [Conditional moments of a first passage time under fast gamma inactivation](conditional-moments-of-a-first-passage-time-under-fast-gamma-inactivation.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. If searchers can start arbitrarily close to the target, the short-time condition may fail, and the first passage time distribution may instead decay algebraically, $\mathbb{P}(\tau\le t)\sim At^p$ (Section 5.2).

## Sources

- Sean D. Lawley, "The Effects of Fast Inactivation on Conditional First Passage Times of Mortal Diffusive Searchers", SIAM Journal on Applied Mathematics 81 (2021), 1–24, <https://doi.org/10.1137/20m1324818>. Published version of arXiv:2003.05515, cited next; locators there refer to the arXiv version.
- S. D. Lawley, "The effects of fast inactivation on conditional first passage times of mortal diffusive searchers", arXiv:2003.05515 (2020), Section 4 (example: simple diffusion), Section 5.2 (other initial conditions). <https://doi.org/10.48550/arXiv.2003.05515>
