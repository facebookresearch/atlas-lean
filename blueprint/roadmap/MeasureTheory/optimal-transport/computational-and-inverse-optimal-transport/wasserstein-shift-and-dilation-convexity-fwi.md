# Convexity of squared $W_2$ distance under signal translations and dilations for FWI

Unlike the oscillatory $L^2$ waveform misfit (which suffers from cycle skipping in full-waveform inversion), the squared $2$-Wasserstein distance $W_2^2(\mu_{s, \alpha}, \mu)$ between a probability density and its translated and dilated copy is globally strictly convex in the shift $s$ and dilation $\alpha$, with exact closed form $|s + (\alpha - 1) m|^2 + (\alpha - 1)^2 V$.

**Theorem (Engquist–Froese, 2014; Engquist–Yang, 2019).** Let $\mu \in \mathcal{P}_2(\mathbb{R}^d)$ be a probability measure with mean $m := \int_{\mathbb{R}^d} x\, d\mu(x)$ and finite total variance $V := \int_{\mathbb{R}^d} |x - m|^2\, d\mu(x) \in [0, \infty)$. For any translation vector $s \in \mathbb{R}^d$ and dilation factor $\alpha > 0$, define the affine transport map $A_{s, \alpha}(x) := \alpha x + s$ and the shifted-dilated signal $\mu_{s, \alpha} := (A_{s, \alpha})_\# \mu \in \mathcal{P}_2(\mathbb{R}^d)$.

1. **Exact quadratic formula:** $A_{s, \alpha}$ is the gradient of the strictly convex potential $\psi(x) = \frac{\alpha}{2}|x|^2 + s \cdot x$, so $A_{s, \alpha}$ is an optimal quadratic transport map from $\mu$ to $\mu_{s, \alpha}$ and

$$
W_2^2(\mu_{s, \alpha}, \mu) = \int_{\mathbb{R}^d} |(\alpha - 1) x + s|^2\, d\mu(x) = \bigl|s + (\alpha - 1) m\bigr|^2 + (\alpha - 1)^2 V.
$$

2. **Global convexity (no cycle skipping):** The misfit $(s, \alpha) \mapsto W_2^2(\mu_{s, \alpha}, \mu)$ is globally convex on $\mathbb{R}^d \times (0, \infty)$ with unique global minimum $0$ at $(s, \alpha) = (0, 1)$ whenever $V > 0$ (strictly convex in $(s, \alpha)$ when $V > 0$, and strictly quadratic $W_2^2(\mu_{s, 1}, \mu) = |s|^2$ in pure translation $s$ for every $\mu \in \mathcal{P}_2(\mathbb{R}^d)$).

**Proof.** Because $\alpha > 0$, $\psi(x) = \frac{\alpha}{2}|x|^2 + s \cdot x$ is convex with $\nabla \psi(x) = \alpha x + s = A_{s, \alpha}(x)$, so by $c$-cyclical monotonicity of $\operatorname{graph}(\nabla\psi)$, $(\operatorname{id}, A_{s, \alpha})_\# \mu$ is an optimal coupling in $\Pi(\mu, \mu_{s, \alpha})$. Expanding $|(\alpha - 1)(x - m) + (s + (\alpha - 1) m)|^2$ and using $\int (x - m)\, d\mu(x) = 0$ cancels the cross term and gives (1). The expression $|s + (\alpha - 1) m|^2 + (\alpha - 1)^2 V$ is a nonnegative quadratic form in $(s, \alpha - 1)$ whose Hessian is positive definite iff $V > 0$, proving (2).

## Depends on

- [Wasserstein distance](../wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Brenier's theorem](../brenier-s-theorem/brenier.md)

## Proof depends on

- [Wasserstein distance](../wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Kantorovich duality attainment and $c$-cyclical monotonicity characterization](../geometric-and-dynamic-optimal-transport/kantorovich-duality-attainment-and-cyclical-monotonicity.md)

## Sources

- B. Engquist and B. D. Froese, [*Application of the Wasserstein metric to seismic signals*](https://doi.org/10.4310/CMS.2014.v12.n5.a7), Commun. Math. Sci. 12(5) (2014), 979–988: Section 2, Theorem 2.1.
- B. Engquist and Y. Yang, [*Seismic imaging and optimal transport*](https://doi.org/10.4310/CIS.2019.v19.n2.a1), Commun. Inf. Syst. 19(2) (2019), 95–145: Section 3.
