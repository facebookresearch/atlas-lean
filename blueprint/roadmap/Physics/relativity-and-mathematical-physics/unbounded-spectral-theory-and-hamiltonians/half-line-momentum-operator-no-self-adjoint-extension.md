# Momentum operator on the half-line has no self-adjoint extension

On $L^2(0, \infty)$, the momentum operator $P = -i\frac{d}{dx}$ on $C_c^\infty(0, \infty)$ is symmetric with deficiency indices $(1, 0)$, so it admits no self-adjoint extension and generates no unitary translation group.

Let $\mathcal{H} = L^2(0, \infty)$ with inner product $\int_0^\infty \overline{\phi}\,\psi\,dx$ (conjugate-linear in the first variable), and define the minimal half-line momentum operator

$$
D(P) = C_c^\infty(0, \infty), \qquad (P\psi)(x) = -i \psi'(x).
$$

**Theorem (Worked capstone: non-extendability on the half-line).**

1. **Dense domain and symmetry:** $C_c^\infty(0, \infty)$ is dense in $L^2(0, \infty)$. For all $\phi, \psi \in C_c^\infty(0, \infty)$, integration by parts on a compact interval $[a, b] \subset (0, \infty)$ containing $\operatorname{supp}(\phi) \cup \operatorname{supp}(\psi)$ yields zero boundary terms and

$$
\langle \phi, P\psi \rangle = \int_0^\infty \overline{\phi(x)}\,(-i\psi'(x))\,dx = \int_0^\infty i\,\overline{\phi'(x)}\,\psi(x)\,dx = \langle P\phi, \psi \rangle,
$$

so $P$ is symmetric.
2. **Adjoint and closure:** The adjoint $P^*$ has domain $D(P^*) = H^1(0, \infty)$ (functions $\psi \in L^2(0, \infty)$ that are locally absolutely continuous on $(0, \infty)$ with weak derivative $\psi' \in L^2(0, \infty)$) and acts by $P^*\psi = -i\psi'$. The closure $\overline{P}$ has domain $H^1_0(0, \infty) = \{\psi \in H^1(0, \infty) : \psi(0) = 0\}$.
3. **Deficiency equations and indices:** A function $\psi \in D(P^*)$ satisfies $P^*\psi = \pm i\psi$ if and only if $-i\psi' = \pm i\psi$, i.e., $\psi' = \mp \psi$ weakly on $(0, \infty)$, whose general locally absolutely continuous solution is $\psi(x) = C e^{\mp x}$ ($C \in \mathbb{C}$). Checking square-integrability on $(0, \infty)$:

$$
\int_0^\infty |e^{-x}|^2\,dx = \int_0^\infty e^{-2x}\,dx = \frac{1}{2} < \infty, \qquad \int_0^\infty |e^{x}|^2\,dx = \int_0^\infty e^{2x}\,dx = +\infty.
$$

Therefore $\ker(P^* - i I) = \operatorname{span}\{e^{-x}\}$ has dimension $n_+(P) = 1$, whereas $\ker(P^* + i I) = \{0\}$ has dimension $n_-(P) = 0$.
4. **Absence of self-adjoint extensions and unitary translations:** Because $n_+(P) = 1 \ne 0 = n_-(P)$, von Neumann's extension theorem implies that $P$ admits **no self-adjoint extension** on $L^2(0, \infty)$. By Stone's theorem, no extension of $P$ generates a strongly continuous one-parameter unitary group on $L^2(0, \infty)$ (right shifts on $(0, \infty)$ form a non-unitary isometric semigroup).

## Depends on

- [Symmetric operators and deficiency indices](symmetric-operators-and-deficiency-indices.md)
- [Von Neumann's self-adjoint extension theorem](von-neumann-self-adjoint-extension-theorem.md)
- [Stone's theorem on one-parameter unitary groups](stone-theorem-unitary-groups.md)

## Proof depends on

- [Von Neumann's self-adjoint extension theorem](von-neumann-self-adjoint-extension-theorem.md)
- [Stone's theorem on one-parameter unitary groups](stone-theorem-unitary-groups.md)

## Sources

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis, Self-Adjointness*, Academic Press, 1975 (ISBN 978-0-12-585002-5)., Chapter X, §X.1, Example 1, pp. 141–143 (symmetric differentiation operator on $(0, \infty)$ with deficiency indices $(1, 0)$).
- K. Schmüdgen, *Unbounded Self-Adjoint Operators on Hilbert Space*, Graduate Texts in Mathematics 265, Springer, 2012. https://doi.org/10.1007/978-94-007-4753-1, Chapter 3, §3.1, and Chapter 13, §13.1 (momentum operator $-i\frac{d}{dx}$ on the half-line with indices $(1, 0)$).
