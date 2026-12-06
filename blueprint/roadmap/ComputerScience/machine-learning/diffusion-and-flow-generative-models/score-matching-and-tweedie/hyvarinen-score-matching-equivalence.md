# Hyvärinen's integration-by-parts score matching equivalence

Under regularity and vanishing coordinatewise boundary terms $p(x) (s_\theta)_i(x) \to 0$, explicit and implicit score matching differ by a constant independent of $\theta$.

Let $d \ge 1$, let $p$ be a strictly positive $C^1$ probability density on $\mathbb{R}^d$, and let $s_\theta : \mathbb{R}^d \to \mathbb{R}^d$ be $C^1$ such that:

1. $\nabla \log p \in L^2(p)$, $s_\theta \in L^2(p)$, and $\nabla \cdot s_\theta \in L^1(p)$;
2. for every $\theta$ and coordinate $i \in \{1, \dots, d\}$, the boundary term vanishes coordinatewise: $p(x) (s_\theta)_i(x) \to 0$ as $\lvert x_i \rvert \to \infty$ with the other coordinates fixed (Hyvärinen, Appendix A, integrates by parts one coordinate at a time).

An alternative argument assumes instead that the flux through growing spheres vanishes, $\int_{\partial B_R} p(x) s_\theta(x) \cdot \nu(x)\, dS(x) \to 0$ as $R \to \infty$, and applies the divergence theorem on balls; that is not the source's hypothesis.

Then the explicit and implicit score matching objectives satisfy the exact identity

$$
J_{\mathrm{ESM}}(\theta) = J_{\mathrm{ISM}}(\theta) + C_p, \qquad C_p = \frac{1}{2} \int_{\mathbb{R}^d} \|\nabla \log p(x)\|_2^2 \, p(x)\, dx,
$$

where the constant $C_p \in [0, \infty)$ does not depend on $\theta$.

The proof expands $\frac{1}{2}\|s_\theta - \nabla \log p\|_2^2$ by completing the square, observes that $p(x) \nabla \log p(x) = \nabla p(x)$, and integrates by parts one coordinate at a time:

$$
-\int_{\mathbb{R}^d} \langle s_\theta(x), \nabla p(x) \rangle\, dx = \int_{\mathbb{R}^d} \bigl(\nabla \cdot s_\theta(x)\bigr) p(x)\, dx.
$$

## Depends on

- [Divergence is the trace of the Jacobian](../divergence-eq-trace-jacobian.md)
- [Explicit and implicit score matching objectives](explicit-and-implicit-score-matching-objectives.md)

## Proof depends on

- [Divergence is the trace of the Jacobian](../divergence-eq-trace-jacobian.md)
- [Explicit and implicit score matching objectives](explicit-and-implicit-score-matching-objectives.md)

## Sources

- A. Hyvärinen, *Estimation of non-normalized statistical models by score matching*, Journal of Machine Learning Research 6(24) (2005), 695–709, Theorem 1. <https://jmlr.org/papers/v6/hyvarinen05a.html>
