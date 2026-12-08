# Obstacle manifold: geodesic short-time constant

This page treats a searcher that diffuses on a compact connected Riemannian manifold, possibly with reflecting obstacles such as organelles in a cell. It asks how fast the probability of reaching a target vanishes at short times. It also asks what this gives for conditional first passage moments under fast gamma inactivation.

Let $M$ be a compact connected $d$-dimensional smooth Riemannian manifold, possibly with boundary. Its boundary components act as reflecting obstacles. Let $X(t)$ be a diffusion on $M$ with characteristic diffusivity $D > 0$. In each coordinate chart, its generator is $\mathcal{L}f = D\sum_{i,j} \partial_{x_i}\big(a_{ij}(x)\,\partial_{x_j} f\big)$. Here $a = (a_{ij})$ is symmetric and continuous, with eigenvalues in a finite interval $(\alpha_1,\alpha_2)$ where $\alpha_1 > 0$. The diffusion reflects from the boundary of $M$.

Let $\tau = \inf\{t > 0 : X(t) \in U_{\mathrm T}\}$ be the first passage time to a target $U_{\mathrm T} \subset M$ that is the closure of its interior. Assume the initial distribution has compact support $U_0 \subset M$ disjoint from the target.

For a smooth path $\omega : [0,1] \to M$, let $l(\omega) = \int_0^1 \sqrt{\dot\omega(s)^{\top} a^{-1}(\omega(s))\,\dot\omega(s)}\,ds$ be its length. Let $d_a(x_0,x) = \inf\{l(\omega) : \omega(0) = x_0,\ \omega(1) = x\}$, where the infimum is over smooth paths that stay in $M$. So a path that crosses an obstacle is not admissible.

Let $\sigma$ be an independent gamma inactivation time with rate $\lambda > 0$ and shape $\beta > 0$, that is $\mathbb{P}(\sigma > t) = \Gamma(\beta,\lambda t)/\Gamma(\beta)$ for $t \ge 0$. Here $\Gamma(\beta,\Lambda) = \int_\Lambda^\infty x^{\beta-1}e^{-x}\,dx$ and $\Gamma(\beta) = \Gamma(\beta,0)$. Write $\mathbb{E}[\tau^m \mid \tau < \sigma] = \mathbb{E}[\tau^m 1_{\tau<\sigma}]/\mathbb{P}(\tau<\sigma)$. Write $f \sim g$ when $f/g \to 1$.

**Theorem.** For diffusion on a manifold with reflecting obstacles: $L$ is the length of the shortest admissible path avoiding the obstacles, from $U_0$ to $U_{\mathrm T}$, that is $L = \inf_{x_0 \in U_0,\, x \in U_{\mathrm T}} d_a(x_0,x) > 0$, and the short-time condition $\lim_{t\to 0^+} t\ln\mathbb{P}(\tau\le t) = -C$ holds with
$$ C = \frac{L^2}{4D} . $$
Combined with the conditional-moment asymptotics, for every $m \ge 1$
$$ \mathbb{E}\big[\tau^m \,\big|\, \tau < \sigma\big] \sim \Big(\frac{L}{2\sqrt{D\lambda}}\Big)^m \quad \text{as } \lambda \to \infty . $$

## Depends on

- [Conditional moments of a first passage time under fast gamma inactivation](conditional-moments-of-a-first-passage-time-under-fast-gamma-inactivation.md)

## Proof depends on

None.

## Expansion

The value of $C$ comes from Norris's extension of Varadhan's formula to manifolds, $\lim_{t\to0}t\ln p(t,x,y) = -d(x,y)^2/(4D)$. It is applied to hitting probabilities as in the theory of fastest first passage times. So searchers that succeed under fast inactivation travel along shortest paths and avoid obstacles. In particular, this confirms the earlier conjecture that the conditional mean first passage time of a strongly inactivated signal scales like the shortest distance divided by $2\sqrt{D\lambda}$. If searchers can start arbitrarily close to the target, the condition fails and the scaling changes.

## Sources

- Sean D. Lawley, "The Effects of Fast Inactivation on Conditional First Passage Times of Mortal Diffusive Searchers", SIAM Journal on Applied Mathematics 81 (2021), 1–24, <https://doi.org/10.1137/20m1324818>. Published version of arXiv:2003.05515, cited next; locators there refer to the arXiv version.
- S. D. Lawley, "The effects of fast inactivation on conditional first passage times of mortal diffusive searchers", arXiv:2003.05515 (2020), Section 4 (example: manifolds with reflecting obstacles) and Section 5.1 (confirmation of the strong-inactivation conjecture). <https://doi.org/10.48550/arXiv.2003.05515>
