# Singular system of the 1D Dirichlet second-integration operator

The integral operator $(T x)(t) = \int_0^\pi G(t, s) x(s)\, ds$ with Dirichlet Green's kernel $G(t, s) = \pi^{-1}\min(t, s)(\pi - \max(t, s))$ on $L^2(0, \pi)$ is a compact, self-adjoint, positive, injective Hilbert–Schmidt operator with exact singular values $\sigma_k = k^{-2}$.

**Theorem.** On the real Hilbert space $H = L^2(0, \pi)$, define $T : H \to H$ by

$$
(T x)(t) := \int_0^\pi G(t, s)\, x(s)\, ds, \qquad G(t, s) := \frac{1}{\pi}\min(t, s)\bigl(\pi - \max(t, s)\bigr) \qquad (t, s \in [0, \pi]).
$$

1. For every $x \in L^2(0, \pi)$, $u = T x$ belongs to $H^2(0, \pi) \cap H_0^1(0, \pi)$ and solves $-u'' = x$ with $u(0) = u(\pi) = 0$.
2. $T$ is a compact, self-adjoint, positive, injective Hilbert–Schmidt operator with Hilbert–Schmidt norm $\|T\|_{\mathrm{HS}}^2 = \sum_{k=1}^\infty k^{-4} = \pi^4/90$.
3. With the orthonormal sine basis $e_k(t) := \sqrt{2/\pi} \sin(k t)$ ($k = 1, 2, \dots$) of $L^2(0, \pi)$, $T$ has exact singular system $(\sigma_k, e_k, e_k)_{k \ge 1}$ with

$$
\sigma_k = k^{-2}, \qquad T e_k = k^{-2} e_k \qquad (k = 1, 2, \dots).
$$

4. $\operatorname{range}(T) = H^2(0, \pi) \cap H_0^1(0, \pi)$ is dense and non-closed in $L^2(0, \pi)$, so recovering $x = -y''$ from $y = T x$ is ill-posed in the sense of Hadamard, and $y \in \operatorname{range}(T)$ holds iff $\sum_{k=1}^\infty k^4 |\langle y, e_k \rangle|^2 < \infty$.

**Proof sketch.** Since $G$ is real, symmetric, and continuous on $[0, \pi]^2$, $T$ is self-adjoint and Hilbert–Schmidt, hence compact. Writing $(T x)(t) = \frac{\pi - t}{\pi}\int_0^t s x(s)\,ds + \frac{t}{\pi}\int_t^\pi (\pi - s) x(s)\,ds$ and differentiating twice gives $u(0) = u(\pi) = 0$ and $-u'' = x$ a.e., so $T$ is injective. Because $-e_k'' = k^2 e_k$ and $e_k(0) = e_k(\pi) = 0$, we obtain $T e_k = k^{-2} e_k$ for all $k \ge 1$, giving the singular system, positivity, and Picard characterization.

## Depends on

- [A compact operator has closed range if and only if it has finite rank](compact-operator-closed-range-finite-rank.md)
- [Singular value expansion of a compact operator](../regularization-of-ill-posed-linear-equations/singular-value-expansion-of-a-compact-operator.md)
- [Picard criterion](../regularization-of-ill-posed-linear-equations/picard-criterion.md)

## Proof depends on

- [A compact operator has closed range if and only if it has finite rank](compact-operator-closed-range-finite-rank.md)
- [Singular value expansion of a compact operator](../regularization-of-ill-posed-linear-equations/singular-value-expansion-of-a-compact-operator.md)
- [Picard criterion](../regularization-of-ill-posed-linear-equations/picard-criterion.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Chapter 2.
- A. Kirsch, [*An Introduction to the Mathematical Theory of Inverse Problems*](https://doi.org/10.1007/978-3-030-63343-1), 3rd ed., Springer, 2021: Chapter 1.
