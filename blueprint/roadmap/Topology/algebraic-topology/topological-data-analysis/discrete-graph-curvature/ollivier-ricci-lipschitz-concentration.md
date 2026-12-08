# Gaussian concentration of Lipschitz functions under positive Ollivier–Ricci curvature

For an ergodic random walk on a metric space with uniform positive Ollivier–Ricci curvature $\kappa > 0$ and bounded jump diameter $\sigma_\infty$, $1$-Lipschitz functions satisfy Gaussian tail concentration $\exp(-t^2/(6D^2))$ up to a threshold $t_{\max}$ and exponential tail decay beyond $t_{\max}$.

Let $(X, d, m)$ be an ergodic random walk on a Polish metric space $(X, d)$ with invariant probability distribution $\nu$ and uniform positive [Ollivier–Ricci curvature](ollivier-ricci-curvature.md) $\kappa(x, y) \ge \kappa > 0$ for all distinct $x, y \in X$. Let $\sigma(x)^2 = \frac{1}{2} \iint d(z, z')^2\,dm_x(z)\,dm_x(z')$ be the local step variance, let $n_x$ be the local dimension/eccentricity factor ($n_x \ge 1$ in general, with $n_x = 1$ always valid), and let $\sigma_\infty = \frac{1}{2} \sup_{x \in X} \operatorname{diam}(\operatorname{supp}(m_x)) < \infty$ be half the maximal one-step support diameter (Ollivier 2009, Definition 18). Set

$$D_x^2 = \frac{\sigma(x)^2}{n_x\, \kappa}, \qquad D^2 = \mathbb{E}_\nu[D_x^2],$$

and suppose $x \mapsto D_x^2$ is $C$-Lipschitz (or bounded by a $C$-Lipschitz function; when $\sigma(x)^2$ is uniformly bounded, Remark 33 allows taking $D^2 = \sup_x \sigma(x)^2 / (n_x \kappa)$ with $C = 0$). Define $t_{\max} = \frac{2 D^2}{\max(2C, 3\sigma_\infty)} > 0$. Then for every $1$-Lipschitz function $f \colon X \to \mathbb{R}$,

$$\nu\bigl(\{x \in X : f(x) > t + \mathbb{E}_\nu[f]\}\bigr) \le \exp\!\left(-\frac{t^2}{6 D^2}\right) \qquad (0 \le t \le t_{\max}),$$

and for $t > t_{\max}$,

$$\nu\bigl(\{x \in X : f(x) > t + \mathbb{E}_\nu[f]\}\bigr) \le \exp\!\left(-\frac{t_{\max}^2}{6 D^2} - \frac{t - t_{\max}}{\max(2C, 3\sigma_\infty)}\right).$$

Applying the same bound to $-f$ gives the two-sided concentration inequality with a factor of $2$, providing the discrete Lévy–Gromov concentration theorem for positively curved Markov chains and graphs.

## Depends on

- [Ollivier–Ricci coarse curvature of a Markov chain and graph](ollivier-ricci-curvature.md)
- [Discrete Bonnet–Myers diameter theorem for Ollivier–Ricci curvature](discrete-bonnet-myers-diameter-bound.md)

## Proof depends on

- [Ollivier–Ricci coarse curvature of a Markov chain and graph](ollivier-ricci-curvature.md)
- [Kantorovich duality and universal bounds for Ollivier–Ricci graph curvature](ollivier-ricci-kantorovich-duality-and-bounds.md)

## Sources

- Y. Ollivier, [Ricci curvature of Markov chains on metric spaces](https://doi.org/10.1016/j.jfa.2008.11.001), *Journal of Functional Analysis* 256 (2009), 810–864, Theorem 33 and Remark 34 (Theorem 32 and Remark 33 in the arXiv version).
