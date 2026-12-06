# Self-adjoint extensions of momentum on a bounded interval

Restricting $P_L = -i\frac{d}{dx}$ from the half-line to a bounded interval $(0, L)$ makes both $e^{-x}$ and $e^{x}$ square-integrable, changing the deficiency indices to $(1, 1)$ and producing a $\mathrm{U}(1)$ family of self-adjoint extensions.

Let $0 < L < \infty$ and $\mathcal{H} = L^2(0, L)$ with inner product $\langle \phi, \psi \rangle = \int_0^L \overline{\phi(x)}\,\psi(x)\,dx$ (conjugate-linear in the first variable). Define the minimal bounded-interval momentum operator

$$
D(P_L) = C_c^\infty(0, L), \qquad (P_L\psi)(x) = -i\psi'(x).
$$

**Theorem (Domain-comparison check: bounded interval $(0, L)$).**

1. **Symmetry, closure, and adjoint:** $P_L$ is densely defined and symmetric on $L^2(0, L)$ by integration by parts. Its closure $\overline{P_L}$ has domain $H^1_0(0, L) = \{\psi \in H^1(0, L) : \psi(0) = \psi(L) = 0\}$, and its adjoint $P_L^*$ has domain $H^1(0, L)$ with $P_L^*\psi = -i\psi'$ and integration-by-parts boundary form

$$
\langle P_L^* u, v \rangle - \langle u, P_L^* v \rangle = i\!\left(\overline{u(L)}\,v(L) - \overline{u(0)}\,v(0)\right) \qquad (u, v \in H^1(0, L)).
$$

2. **Equal deficiency indices $(1, 1)$:** Solving $P_L^*\psi = \pm i\psi$ gives $\psi(x) = C e^{\mp x}$. Because $L < \infty$, both exponentials are square-integrable on $(0, L)$:

$$
\int_0^L |e^{-x}|^2\,dx = \frac{1 - e^{-2L}}{2} < \infty, \qquad \int_0^L |e^{x}|^2\,dx = \frac{e^{2L} - 1}{2} < \infty.
$$

Hence $\mathcal{K}_+(P_L) = \operatorname{span}\{e^{-x}\}$ and $\mathcal{K}_-(P_L) = \operatorname{span}\{e^{x}\}$, giving $n_+(P_L) = n_-(P_L) = 1$.
3. **$\mathrm{U}(1)$ family of self-adjoint extensions:** By von Neumann's extension theorem, the self-adjoint extensions of $P_L$ are precisely the operators $P_{L, \theta}$ ($\theta \in [0, 2\pi)$) given by $P_{L, \theta}\psi = -i\psi'$ on

$$
D(P_{L, \theta}) = \left\{ \psi \in H^1(0, L) : \psi(L) = e^{i\theta} \psi(0) \right\}.
$$

Each $P_{L, \theta}$ has purely discrete spectrum $\{(2\pi k + \theta)/L : k \in \mathbb{Z}\}$, with orthonormal eigenfunctions $L^{-1/2} e^{i(2\pi k + \theta)x/L}$.

## Depends on

- [Von Neumann's self-adjoint extension theorem](von-neumann-self-adjoint-extension-theorem.md)

## Proof depends on

- [Von Neumann's self-adjoint extension theorem](von-neumann-self-adjoint-extension-theorem.md)
- [Stone's theorem on one-parameter unitary groups](stone-theorem-unitary-groups.md)
- [Momentum operator on the half-line has no self-adjoint extension](half-line-momentum-operator-no-self-adjoint-extension.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis, Self-Adjointness*, Academic Press, 1975 (ISBN 978-0-12-585002-5).
- K. Schmüdgen, *Unbounded Self-Adjoint Operators on Hilbert Space*, Graduate Texts in Mathematics 265, Springer, 2012. https://doi.org/10.1007/978-94-007-4753-1.
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014. https://doi.org/10.1090/gsm/157, Chapter 2, §2.6, the example (2.109)–(2.113), for the interval $(0, 2\pi)$.
- G. Bonneau, J. Faraut and G. Valent, "Self-adjoint extensions of operators and the teaching of quantum mechanics", *American Journal of Physics* 69 (2001), 322–331. https://doi.org/10.1119/1.1328351, §5.3 (pp. 8–9), (14) and (15), and Appendix A.3 (p. 19): deficiency indices $(1, 1)$, the $\mathrm{U}(1)$ family $\psi(L) = e^{i\theta}\psi(0)$, and the discrete spectrum with its orthonormal eigenfunctions, for general $L$.
