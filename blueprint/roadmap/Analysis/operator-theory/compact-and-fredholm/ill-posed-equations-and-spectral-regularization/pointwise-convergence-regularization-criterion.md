# Pointwise convergence criterion for linear regularization methods

A family of bounded linear operators $(R_\alpha)_{\alpha > 0}$ yields a convergent linear regularization method with an a priori parameter choice $\alpha(\delta)$ if $R_\alpha y \to T^\dagger y$ pointwise on $\mathcal{D}(T^\dagger)$ and $\delta \|R_{\alpha(\delta)}\| \to 0$, and its operator norms must blow up whenever $\operatorname{range}(T)$ is not closed.

**Theorem.** Let $T : H_1 \to H_2$ be a bounded linear operator between Hilbert spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and let $(R_\alpha)_{\alpha > 0} \subset \mathcal{B}(H_2, H_1)$ satisfy $R_\alpha y \to T^\dagger y$ as $\alpha \to 0^+$ for every $y \in \mathcal{D}(T^\dagger)$.

1. For any a priori rule $\alpha : (0, \infty) \to (0, \infty)$ satisfying $\lim_{\delta \to 0^+} \alpha(\delta) = 0$ and $\lim_{\delta \to 0^+} \delta \|R_{\alpha(\delta)}\| = 0$, the pair $(R_\alpha, \alpha)$ is a convergent regularization method, with error decomposition

$$
\|R_{\alpha(\delta)} y^\delta - T^\dagger y\| \le \|R_{\alpha(\delta)} y - T^\dagger y\| + \delta \|R_{\alpha(\delta)}\| \qquad (\|y^\delta - y\| \le \delta).
$$

2. Conversely, if $\operatorname{range}(T)$ is not closed in $H_2$, then $\lim_{\alpha \to 0^+} \|R_\alpha\| = \infty$ (equivalently, every sequence $\alpha_n \to 0^+$ satisfies $\lim_{n \to \infty} \|R_{\alpha_n}\| = \infty$, so no subsequence can remain uniformly bounded).

**Proof sketch.** Part (1) follows from the triangle inequality $R_\alpha y^\delta - T^\dagger y = R_\alpha(y^\delta - y) + (R_\alpha y - T^\dagger y)$. For part (2), if $\liminf_{\alpha \to 0^+} \|R_\alpha\| < \infty$, there would exist a sequence $\alpha_n \to 0^+$ and a constant $M < \infty$ with $\|R_{\alpha_n}\| \le M$ for all $n$. Then every $y \in \mathcal{D}(T^\dagger)$ would satisfy $\|T^\dagger y\| = \lim_{n \to \infty} \|R_{\alpha_n} y\| \le M \|y\|$, making $T^\dagger$ bounded on $\mathcal{D}(T^\dagger)$ and contradicting that $\operatorname{range}(T)$ is not closed.

## Depends on

- [Linear regularization method and parameter choice rule](linear-regularization-method.md)
- [Boundedness of the Moore–Penrose inverse is equivalent to closed range](moore-penrose-bounded-iff-closed-range.md)

## Proof depends on

- [Linear regularization method and parameter choice rule](linear-regularization-method.md)
- [Boundedness of the Moore–Penrose inverse is equivalent to closed range](moore-penrose-bounded-iff-closed-range.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Section 3.1.
- A. Kirsch, [*An Introduction to the Mathematical Theory of Inverse Problems*](https://doi.org/10.1007/978-3-030-63343-1), 3rd ed., Springer, 2021: Chapter 2.
