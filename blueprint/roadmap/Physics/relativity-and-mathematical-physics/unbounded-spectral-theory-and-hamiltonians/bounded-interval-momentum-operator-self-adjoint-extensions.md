# Self-adjoint extensions of momentum on a bounded interval

Restricting $P_L = -i\frac{d}{dx}$ from the half-line to a bounded interval $(0, L)$ makes both $e^{-x}$ and $e^{x}$ square-integrable, changing the deficiency indices to $(1, 1)$ and producing a $\mathrm{U}(1)$ family of self-adjoint extensions.

Let $0 < L < \infty$, $\mathcal{H} = L^2(0, L)$, and let $D_{\max}(0, L)$ be the space of functions $\psi$ absolutely continuous on $[0, L]$ with $\psi, \psi' \in L^2(0, L)$. Define the momentum operator

$$
D_0(P_L) = \{\psi \in D_{\max}(0, L) : \psi(0) = \psi(L) = 0\}, \qquad (P_L\psi)(x) = -i\psi'(x).
$$

**Theorem (bounded interval $(0, L)$).**

1. $P_L$ is symmetric and closed, and its adjoint is $P_L^*\psi = -i\psi'$ on $D(P_L^*) = D_{\max}(0, L)$.
2. Both solutions $\psi_\pm(x) = C_\pm e^{\mp x}$ of $P_L^*\psi_\pm = \pm i\psi_\pm$ lie in $L^2(0, L)$, so the deficiency indices of $P_L$ are $(1, 1)$.
3. The self-adjoint extensions of $P_L$ are the operators $P_{L, \theta}\psi = -i\psi'$, $\theta \in [0, 2\pi)$, on

$$
D(P_{L, \theta}) = \left\{ \psi \in D_{\max}(0, L) : \psi(L) = e^{i\theta} \psi(0) \right\}.
$$

4. Each $P_{L, \theta}$ has purely discrete spectrum $\{(2\pi k + \theta)/L : k \in \mathbb{Z}\}$, with orthonormal eigenfunctions $L^{-1/2} e^{i(2\pi k + \theta)x/L}$.

## Depends on

- [Symmetric operators and deficiency indices](symmetric-operators-and-deficiency-indices.md)
- [Von Neumann's self-adjoint extension theorem](von-neumann-self-adjoint-extension-theorem.md)

## Proof depends on

- [Von Neumann's self-adjoint extension theorem](von-neumann-self-adjoint-extension-theorem.md)
- [Momentum operator on the half-line has no self-adjoint extension](half-line-momentum-operator-no-self-adjoint-extension.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis, Self-Adjointness*, Academic Press, 1975 (ISBN 978-0-12-585002-5).
- K. Schmüdgen, *Unbounded Self-Adjoint Operators on Hilbert Space*, Graduate Texts in Mathematics 265, Springer, 2012. https://doi.org/10.1007/978-94-007-4753-1.
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014. https://doi.org/10.1090/gsm/157, Chapter 2, §2.6, the example (2.109)–(2.113), for the interval $(0, 2\pi)$.
- G. Bonneau, J. Faraut and G. Valent, "Self-adjoint extensions of operators and the teaching of quantum mechanics", *American Journal of Physics* 69 (2001), 322–331. https://doi.org/10.1119/1.1328351; pages below are those of the preprint arXiv:quant-ph/0103153v1: §5.3 (pp. 7–9), (14) and (15), and Appendix A.3 (p. 19).
