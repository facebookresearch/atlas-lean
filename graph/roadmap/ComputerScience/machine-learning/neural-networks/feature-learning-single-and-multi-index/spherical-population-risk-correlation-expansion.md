# Spherical population risk and correlation expansion for single-index models

For a single-index model with a regular link $\phi \in L^2(\gamma_1)$ satisfying Ben Arous–Gheissari–Jagannath Proposition 2.1, the population squared loss on $\mathbb{S}^{d-1}$ depends solely on the overlap $m = \langle \theta, \theta^* \rangle$ via $\Phi(m) = \frac{\sigma^2}{2} + \sum_{k \ge k^*} \frac{c_k^2}{k!}(1 - m^k)$.

In the single-index model $y = \phi(\langle x, \theta^* \rangle) + \varepsilon$ with $x \sim \mathcal{N}(0, I_d)$, independent noise of variance $\sigma^2$ with finite $(4 + \delta_0)$-th moment for some $\delta_0 > 0$, and a nonconstant link $\phi$ with Hermite coefficients $c_k = \mathbb{E}[\phi(Z) h_k(Z)]$ and information exponent $k^* = k^*(\phi) \ge 1$ obeying the smoothness and polynomial-growth hypotheses of Ben Arous–Gheissari–Jagannath Proposition 2.1 (under which Assumptions A and B hold), the population squared risk $L(\theta) = \frac{1}{2} \mathbb{E}[(\phi(\langle x, \theta \rangle) - y)^2]$ for any $\theta \in \mathbb{S}^{d-1}$ equals

$$
L(\theta) = \Phi\bigl(\langle \theta, \theta^* \rangle\bigr) = \frac{\sigma^2}{2} + \sum_{k = k^*}^\infty \frac{c_k^2}{k!} \bigl(1 - m^k\bigr), \qquad m = \langle \theta, \theta^* \rangle.
$$

By Ben Arous–Gheissari–Jagannath Corollary 2.2, the population loss has information exponent $1$ (Definition 1.2) if and only if $c_1 \ne 0$, information exponent $2$ if and only if $c_1 = 0$ and $c_2 \ne 0$, and information exponent at least $3$ if and only if $c_1 = c_2 = 0$.

## Depends on

- [Single-index regression model and link function](single-index-model-and-link-function.md)
- [Hermite expansion and information exponent of a link function](hermite-expansion-and-information-exponent.md)

## Proof depends on

- [Gaussian Hermite inner-product identity](hermite-gaussian-inner-product-identity.md)

## Sources

- G. Ben Arous, R. Gheissari, and A. Jagannath, *Online stochastic gradient descent on non-convex losses from high-dimensional inference*, Journal of Machine Learning Research 22(106) (2021), 1–51, Section 2.1, Proposition 2.1 and Corollary 2.2. <https://jmlr.org/papers/v22/20-1288.html>
