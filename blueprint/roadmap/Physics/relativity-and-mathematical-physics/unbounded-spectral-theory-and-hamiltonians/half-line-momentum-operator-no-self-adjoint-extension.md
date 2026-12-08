# Momentum operator on the half-line has no self-adjoint extension

On $L^2(0, \infty)$, the momentum operator $P = -i\frac{d}{dx}$ with boundary condition $\psi(0) = 0$ is symmetric with deficiency indices $(1, 0)$ and admits no self-adjoint extension.

Let $\mathcal{H} = L^2(0, \infty)$, and let $D_{\max}(0, \infty)$ be the space of functions $\psi$ that are absolutely continuous on every bounded subinterval of $[0, \infty)$ with $\psi, \psi' \in L^2(0, \infty)$. Define the momentum operator

$$
D_0(P) = \{\psi \in D_{\max}(0, \infty) : \psi(0) = 0\}, \qquad (P\psi)(x) = -i \psi'(x).
$$

**Theorem (non-extendability on the half-line).**

1. $P$ is symmetric and closed, and its adjoint is $P^*\psi = -i\psi'$ on $D(P^*) = D_{\max}(0, \infty)$.
2. The solutions of $P^*\psi_\pm = \pm i\psi_\pm$ are $\psi_\pm(x) = C_\pm e^{\mp x}$, and only $\psi_+$ lies in $L^2(0, \infty)$, so the deficiency indices of $P$ are $(1, 0)$.
3. $P$ has no self-adjoint extension.

## Depends on

- [Symmetric operators and deficiency indices](symmetric-operators-and-deficiency-indices.md)
- [Von Neumann's self-adjoint extension theorem](von-neumann-self-adjoint-extension-theorem.md)

## Proof depends on

- [Von Neumann's self-adjoint extension theorem](von-neumann-self-adjoint-extension-theorem.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis, Self-Adjointness*, Academic Press, 1975 (ISBN 978-0-12-585002-5).
- K. Schmüdgen, *Unbounded Self-Adjoint Operators on Hilbert Space*, Graduate Texts in Mathematics 265, Springer, 2012. https://doi.org/10.1007/978-94-007-4753-1.
- G. Bonneau, J. Faraut and G. Valent, "Self-adjoint extensions of operators and the teaching of quantum mechanics", *American Journal of Physics* 69 (2001), 322–331. https://doi.org/10.1119/1.1328351; pages below are those of the preprint arXiv:quant-ph/0103153v1: §5.2 (p. 7) and Appendix A.2 (p. 18), (47).
