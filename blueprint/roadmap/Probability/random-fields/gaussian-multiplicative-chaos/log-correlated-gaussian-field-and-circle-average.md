# Log-correlated Gaussian field and circle-average regularization

A log-correlated Gaussian field on a domain $D \subset \mathbb{R}^d$ has covariance kernel $K(x, y) = \log(1/|x - y|) + g(x, y)$ with bounded continuous $g$, and its circle-average regularization $h_\varepsilon(x)$ satisfies $\operatorname{Var}(h_\varepsilon(x)) = \log(1/\varepsilon) + O(1)$.

Let $d \ge 1$ and let $D \subset \mathbb{R}^d$ be a bounded open domain. A centered Gaussian random distribution $h$ on $D$ is **log-correlated** if its covariance kernel has the form

$$
K(x, y) = \log\frac{1}{|x - y|} + g(x, y), \qquad x, y \in D,
$$

where $g : D \times D \to \mathbb{R}$ is continuous and bounded on compact subsets (for $d = 2$, the continuum zero-boundary GFF is the canonical example with $K = G_D$ and $g(x, y) = \log(\operatorname{CR}(x; D))$ on the diagonal, where $\operatorname{CR}(x; D)$ is the conformal radius). For the planar GFF and $\varepsilon > 0$ with $B(x, \varepsilon) \subset D$, the **circle-average process** $h_\varepsilon(x)$ (obtained by integrating $h$ against uniform measure on $\partial B(x, \varepsilon)$) is jointly continuous in $(x, \varepsilon)$ with variance

$$
\operatorname{Var}\bigl(h_\varepsilon(x)\bigr) = \log\frac{1}{\varepsilon} + \log \operatorname{CR}(x; D),
$$

and for fixed $x \in D$ and $t_0 = \log(1/\operatorname{dist}(x, \partial D))$, the process $t \mapsto h_{e^{-(t_0 + t)}}(x) - h_{e^{-t_0}}(x)$ ($t \ge 0$) is a standard real Brownian motion.

## Depends on

- [Existence of Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)

## Proof depends on

- [Existence of Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Continuum zero-boundary Gaussian free field](../gaussian-free-field/continuum-gaussian-free-field.md)

## Sources

- B. Duplantier and S. Sheffield, *Liouville quantum gravity and KPZ*, Invent. Math. 185 (2011), 333–393, Section 3.1, Proposition 3.1 and Proposition 3.3, [Springer](https://doi.org/10.1007/s00222-010-0308-1).
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492), Chapter 3 (circle averages and log-correlated fields).
