# Weyl's eigenvalue counting law with sharp Hörmander remainder

On a compact smooth $n$-dimensional Riemannian manifold $(M, g)$ without boundary ($n \ge 1$), the eigenvalue counting function $N(\lambda)$ of the nonnegative Laplace–Beltrami operator $-\Delta_g$ obeys Weyl's asymptotic law with the sharp remainder $O(\lambda^{(n-1)/2})$ as $\lambda \to +\infty$.

Let $0 = \lambda_0 \le \lambda_1 \le \lambda_2 \le \cdots \to +\infty$ be the eigenvalues of $-\Delta_g$ counted with multiplicity, let $N(\lambda) = \#\{j : \lambda_j \le \lambda\}$, and let $\omega_n = \pi^{n/2} / \Gamma(n/2 + 1)$ denote the volume of the unit ball in $\mathbb{R}^n$.

**Theorem (Hörmander).** As $\lambda \to +\infty$,

$$
N(\lambda) = \frac{\omega_n \operatorname{Vol}_g(M)}{(2\pi)^n} \lambda^{n/2} + O\!\left(\lambda^{(n-1)/2}\right).
$$

**Semiclassical formulation.** More generally, if $P(h) = -h^2 \Delta_g + V$ (with $V \in C^\infty(M; \mathbb{R})$) has principal symbol $p(x, \xi) = |\xi|_g^2 + V(x)$ and $E \in \mathbb{R}$ is a noncritical energy value ($dp \neq 0$ on $p^{-1}(E)$), then the number $N_h(E)$ of eigenvalues of $P(h)$ in $(-\infty, E]$ satisfies

$$
N_h(E) = \frac{1}{(2\pi h)^n} \left( \operatorname{Vol}_{T^*M}(\{p \le E\}) + O(h) \right) \qquad \text{as } h \to 0^+.
$$

The remainder $O(\lambda^{(n-1)/2})$ (equivalently $O(h^{1-n})$) is sharp without dynamical assumptions, being attained on the round unit sphere $S^n$ where eigenvalue multiplicities grow like $\lambda^{(n-1)/2}$.

## Depends on

- [Eigenvalue counting function](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/counting-function.md)
- [Semiclassical counting coefficient](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/semiclassical-counting-coefficient.md)
- [Helffer–Sjöstrand semiclassical functional calculus and trace formula](helffer-sjostrand-semiclassical-functional-calculus.md)

## Proof depends on

- [Helffer–Sjöstrand semiclassical functional calculus and trace formula](helffer-sjostrand-semiclassical-functional-calculus.md)
- [Semiclassical Egorov theorem](semiclassical-egorov-theorem.md)
- [Homogeneous canonical relations and Fourier integral operators](../fourier-integral-operators/canonical-relations-and-fourier-integral-operators.md)
- [Stationary phase asymptotic expansion](../../distributions/oscillatory-integrals-and-kernels/stationary-phase-asymptotics.md)

## Sources

- Lars Hörmander, "The spectral function of an elliptic operator", *Acta Mathematica* **121** (1968), 193–218, Theorems 1.1 and 4.4, [DOI: 10.1007/bf02391913](https://doi.org/10.1007/bf02391913).
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Theorem 29.1.5, [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9).
- Mouez Dimassi and Johannes Sjöstrand, *Spectral Asymptotics in the Semi-Classical Limit*, LMS Lecture Note Series 268, Cambridge University Press, 1999, Chapters 9 and 10, [DOI: 10.1017/CBO9780511662195](https://doi.org/10.1017/CBO9780511662195).
- Maciej Zworski, *Semiclassical Analysis*, Graduate Studies in Mathematics 138, American Mathematical Society, 2012, Section 14.3 (Theorem 14.11, leading asymptotics), [DOI: 10.1090/gsm/138](https://doi.org/10.1090/gsm/138).
