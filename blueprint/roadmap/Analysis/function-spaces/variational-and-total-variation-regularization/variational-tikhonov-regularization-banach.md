# Convex variational Tikhonov regularization in Banach spaces

Banach-space variational regularization stabilizes an ill-posed operator equation $A x = y^\delta$ by minimizing a data-fidelity norm power plus a weighted proper, convex, weakly lower semicontinuous penalty functional $\mathcal{R}$.

Let $X$ and $Y$ be real Banach spaces (with $X$ equipped with a topology $\tau_X$ weaker than its norm topology, such as the weak or weak-$*$ topology), let $A : X \to Y$ be a bounded linear operator that is sequentially $\tau_X$-to-weak continuous, let $1 \le p < \infty$, and let $\mathcal{R} : X \to [0, \infty]$ be a proper, convex, $\tau_X$-sequentially lower semicontinuous regularization functional with nonempty effective domain $\mathcal{D}(\mathcal{R}) = \{x \in X : \mathcal{R}(x) < \infty\}$. For noisy data $y^\delta \in Y$ and regularization parameter $\alpha > 0$, the **variational Tikhonov functional** is

$$
J_\alpha(x; y^\delta) := \frac{1}{p} \|A x - y^\delta\|_Y^p + \alpha \mathcal{R}(x) \qquad (x \in X).
$$

Given exact data $y^\dagger \in A(\mathcal{D}(\mathcal{R}))$, an element $x^\dagger \in \mathcal{D}(\mathcal{R})$ is called an **$\mathcal{R}$-minimizing solution** of $A x = y^\dagger$ if $A x^\dagger = y^\dagger$ and $\mathcal{R}(x^\dagger) = \inf\{\mathcal{R}(x) : x \in \mathcal{D}(\mathcal{R}),\ A x = y^\dagger\}$. When $X$ and $Y$ are Hilbert spaces, $p = 2$, and $\mathcal{R}(x) = \frac{1}{2}\|x\|_X^2$, $J_\alpha$ equals one-half of the quadratic [Tikhonov functional](../../convex-analysis-and-variations/tikhonov-regularization/tikhonov-functional.md) with parameter $\Lambda = \alpha$.

## Depends on

- [Tikhonov functional](../../convex-analysis-and-variations/tikhonov-regularization/tikhonov-functional.md)

## Proof depends on

None.

## Sources

- O. Scherzer, M. Grasmair, H. Grossauer, M. Haltmeier, and F. Lenzen, [*Variational Methods in Imaging*](https://doi.org/10.1007/978-0-387-69277-7), Applied Mathematical Sciences 167, Springer, 2009: Section 3.2.
- T. Schuster, B. Kaltenbacher, B. Hofmann, and K. S. Kazimierski, [*Regularization Methods in Banach Spaces*](https://doi.org/10.1515/9783110255720), De Gruyter, 2012: Section 3.1.
