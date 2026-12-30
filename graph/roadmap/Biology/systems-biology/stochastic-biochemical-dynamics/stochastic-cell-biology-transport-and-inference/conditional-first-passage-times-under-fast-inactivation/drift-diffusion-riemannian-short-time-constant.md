# Drift diffusion: Riemannian short-time constant

This page treats a searcher in $\mathbb{R}^d$ that follows an Itô diffusion with space-dependent drift and anisotropic, space-dependent diffusivity. It asks how fast the probability of reaching a target vanishes at short times. It also asks what this gives for conditional first passage moments under fast gamma inactivation.

Let $X(t)$ be a searcher in $\mathbb{R}^d$ that follows the Itô diffusion $dX = b(X)\,dt + \sqrt{2D}\,\Sigma(X)\,dW$. Here $D > 0$ is a characteristic diffusivity and $b : \mathbb{R}^d \to \mathbb{R}^d$ is the drift. The function $\Sigma : \mathbb{R}^d \to \mathbb{R}^{d\times n}$ is dimensionless, and $W$ is a standard $n$-dimensional Brownian motion. Assume that $b$ is bounded and uniformly Hölder continuous. Assume that $a = \Sigma\Sigma^{\top}$ is uniformly Hölder continuous and uniformly elliptic, with eigenvalues in a finite interval $(\alpha_1,\alpha_2)$ where $\alpha_1 > 0$.

Let $\tau = \inf\{t > 0 : X(t) \in U_{\mathrm T}\}$ be the first passage time to a target $U_{\mathrm T}$ that is the closure of its interior, with $\mathbb{R}^d \setminus U_{\mathrm T}$ bounded. Assume the initial distribution has compact support $U_0$ disjoint from the target.

For a smooth path $\omega : [0,1] \to \mathbb{R}^d$, its length in the Riemannian metric $a^{-1}$ is $l(\omega) = \int_0^1 \sqrt{\dot\omega(s)^{\top} a^{-1}(\omega(s))\,\dot\omega(s)}\,ds$. Let $d_a(x_0,x) = \inf\{l(\omega) : \omega(0) = x_0,\ \omega(1) = x\}$ be the geodesic distance.

Let $\sigma$ be an independent gamma inactivation time with rate $\lambda > 0$ and shape $\beta > 0$, that is $\mathbb{P}(\sigma > t) = \Gamma(\beta,\lambda t)/\Gamma(\beta)$ for $t \ge 0$. Here $\Gamma(\beta,\Lambda) = \int_\Lambda^\infty x^{\beta-1}e^{-x}\,dx$ and $\Gamma(\beta) = \Gamma(\beta,0)$. Write $\mathbb{E}[\tau^m \mid \tau < \sigma] = \mathbb{E}[\tau^m 1_{\tau<\sigma}]/\mathbb{P}(\tau<\sigma)$. Write $f \sim g$ when $f/g \to 1$.

**Theorem.** The short-time condition $\lim_{t\to 0^+} t\ln\mathbb{P}(\tau\le t) = -C$ holds with

$$ C = \frac{L^2}{4D} , $$

where $L$ is the geodesic distance in the Riemannian metric $a^{-1}$, independent of $b$, from $U_0$ to $U_{\mathrm T}$, that is $L = \inf_{x_0 \in U_0,\, x \in U_{\mathrm T}} d_a(x_0,x) > 0$. Combined with the conditional-moment asymptotics, for every $m \ge 1$

$$ \mathbb{E}\big[\tau^m \,\big|\, \tau < \sigma\big] \sim \Big(\frac{L}{2\sqrt{D\lambda}}\Big)^m \quad \text{as } \lambda \to \infty . $$

## Depends on

- [Conditional moments of a first passage time under fast gamma inactivation](conditional-moments-of-a-first-passage-time-under-fast-gamma-inactivation.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Searchers that succeed under fast inactivation avoid slow-diffusion regions, and they are unaffected by drift (Section 4.2). If searchers can start arbitrarily close to the target, the short-time condition may fail, and the first passage time distribution may instead decay algebraically, $\mathbb{P}(\tau\le t)\sim At^p$ (Section 5.2).

## Sources

- Sean D. Lawley, "The Effects of Fast Inactivation on Conditional First Passage Times of Mortal Diffusive Searchers", SIAM Journal on Applied Mathematics 81 (2021), 1–24, <https://doi.org/10.1137/20m1324818>. Published version of arXiv:2003.05515, cited next; locators there refer to the arXiv version.
- S. D. Lawley, "The effects of fast inactivation on conditional first passage times of mortal diffusive searchers", arXiv:2003.05515 (2020), Section 4 (example: space-dependent drift and diffusivity), Section 5.2 (other initial conditions). <https://doi.org/10.48550/arXiv.2003.05515>
