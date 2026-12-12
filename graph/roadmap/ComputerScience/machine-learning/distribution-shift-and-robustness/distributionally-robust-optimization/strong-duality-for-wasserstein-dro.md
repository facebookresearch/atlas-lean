# Strong duality for Wasserstein distributionally robust optimization

The worst-case expected loss over a Wasserstein ball around a nominal distribution equals a one-dimensional dual minimization over a Lagrange multiplier, finite exactly when the loss has finite growth rate relative to the transport cost.

**Theorem (strong duality for Wasserstein distributionally robust optimization).** Let $(\Xi, d)$ be a Polish space, $p \in [1, \infty)$, $\nu$ a Borel probability measure on $\Xi$, $\theta > 0$ a radius, and $\Psi \in L^1(\nu)$ a measurable loss. For $\lambda \ge 0$ and $\zeta \in \Xi$ put

$$
\Phi(\lambda, \zeta) = \inf_{\xi \in \Xi} \bigl[ \lambda \, d^p(\xi, \zeta) - \Psi(\xi) \bigr],
$$

and define the growth rate $\kappa = \inf\bigl\{ \lambda \ge 0 : \int_\Xi \Phi(\lambda, \zeta) \, \nu(d\zeta) > -\infty \bigr\} \in [0, \infty]$. Consider

$$
v_P = \sup_{\mu : W_p(\mu, \nu) \le \theta} \int_\Xi \Psi \, d\mu, \qquad v_D = \inf_{\lambda \ge 0} \Bigl\{ \lambda \theta^p - \int_\Xi \Phi(\lambda, \zeta) \, \nu(d\zeta) \Bigr\}.
$$

If $\kappa < \infty$, then $v_P = v_D < \infty$; if $\kappa = \infty$, then $v_P = v_D = \infty$.

The growth rate is defined through $\Phi$, not through the behaviour of $\Psi$ at infinity: for $\Xi = \mathbb{R}$, $\nu = \delta_0$ and $\Psi(1/j) = j$ for $j \in \mathbb{N}$, $\Psi = 0$ elsewhere, one has $\Phi(\lambda, 0) = -\infty$ for every $\lambda$, so $\kappa = \infty$ and $v_P = v_D = \infty$, consistent with the measures $\delta_{1/j}$ in the ball. When in addition $\Psi$ is upper semicontinuous and bounded subsets of $\Xi$ are totally bounded, the source gives necessary and sufficient conditions for a worst-case distribution to exist, and when $\nu$ is the empirical measure of $N$ points and one exists, it can be chosen supported on at most $N + 1$ points.

## Expansion

Weak duality follows by bounding $\int \Psi \, d\mu$ through any coupling $\gamma$ of $\mu$ and $\nu$ with transport cost at most $\theta^p$ and adding $\lambda(\theta^p - \int d^p \, d\gamma) \ge 0$. For the converse, the proof constructs, for each $\lambda$ above the optimal multiplier, primal distributions that move mass from each $\zeta$ to near-minimizers of $\lambda d^p(\xi, \zeta) - \Psi(\xi)$ through a measurable selection, and splits mass between two such points to meet the budget exactly; when $\kappa = \infty$ the same construction produces primal values tending to infinity. Upper semicontinuity is used only for existence of worst-case distributions. Pages needed: Wasserstein balls and couplings, measurable selection of near-minimizers, the growth rate and its properties, the two-point mass-splitting construction, and the structure of worst cases for empirical nominal measures.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Gao and A. Kleywegt, *Distributionally robust stochastic optimization with Wasserstein distance*, Mathematics of Operations Research 48(2), 603-655, 2023, Definition 4 and Theorem 1, with numbering as in arXiv:1604.02199v3. <https://doi.org/10.1287/moor.2022.1275>
- J. Blanchet and K. Murthy, *Quantifying distributional model risk via optimal transport*, Mathematics of Operations Research 44(2), 565-600, 2019, Theorem 1. <https://doi.org/10.1287/moor.2018.0936>
