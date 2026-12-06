# Kato's theorem on self-adjointness of atomic Schrödinger Hamiltonians

For every real potential $V \in L^2(\mathbb{R}^3) + L^\infty(\mathbb{R}^3)$, including atomic Coulomb potentials, $V$ is infinitesimally $(-\Delta)$-bounded, so $H = -\Delta + V$ is self-adjoint on $H^2(\mathbb{R}^3)$ and bounded below.

On $L^2(\mathbb{R}^3)$, the free kinetic energy operator $H_0 = -\Delta$ defined via the Fourier transform $\widehat{H_0 \psi}(\xi) = |\xi|^2 \widehat{\psi}(\xi)$ on the Sobolev space $D(H_0) = H^2(\mathbb{R}^3)$ is self-adjoint, nonnegative, and essentially self-adjoint on $C_c^\infty(\mathbb{R}^3)$.

**Theorem (Kato 1951).**

1. **One-particle Schrödinger operator:** Let $V : \mathbb{R}^3 \to \mathbb{R}$ be measurable and decompose as $V = V_1 + V_2$ with $V_1 \in L^2(\mathbb{R}^3)$ and $V_2 \in L^\infty(\mathbb{R}^3)$. Then multiplication by $V$ is infinitesimally $H_0$-bounded: for every $\varepsilon > 0$ there exists $b_\varepsilon > 0$ such that

$$
\|V\psi\|_{L^2} \le \varepsilon\,\|-\Delta\psi\|_{L^2} + b_\varepsilon\,\|\psi\|_{L^2} \qquad \text{for all } \psi \in H^2(\mathbb{R}^3).
$$

Consequently, by the Kato–Rellich theorem, $H = -\Delta + V$ is self-adjoint on $H^2(\mathbb{R}^3)$, essentially self-adjoint on $C_c^\infty(\mathbb{R}^3)$, and bounded below.
2. **Multi-particle atomic Hamiltonian:** For $N \ge 1$ particles with positions $x_1, \dots, x_N \in \mathbb{R}^3$, positive masses $m_j > 0$, $M \ge 1$ fixed nuclei of charges $Z_1, \dots, Z_M \in \mathbb{R}$ at distinct positions $R_1, \dots, R_M \in \mathbb{R}^3$, and pair couplings $e_{ij} \in \mathbb{R}$, the Coulomb Hamiltonian

$$
H = -\sum_{j=1}^N \frac{1}{2m_j} \Delta_{x_j} - \sum_{j=1}^N \sum_{k=1}^M \frac{Z_k}{|x_j - R_k|} + \sum_{1 \le i < j \le N} \frac{e_{ij}}{|x_i - x_j|}
$$

is self-adjoint on $H^2(\mathbb{R}^{3N})$, essentially self-adjoint on $C_c^\infty(\mathbb{R}^{3N})$, and bounded below.

The key analytic inputs are the three-dimensional Sobolev bound

$$
\|\psi\|_{L^\infty} \le \varepsilon \|-\Delta\psi\|_{L^2} + C_\varepsilon \|\psi\|_{L^2}
$$

and the cutoff decomposition $|x|^{-1} = |x|^{-1}\mathbf{1}_{|x|\le R} + |x|^{-1}\mathbf{1}_{|x|>R}$, which places the Coulomb potential in $L^2(\mathbb{R}^3) + L^\infty(\mathbb{R}^3)$.

## Depends on

- [Kato–Rellich perturbation theorem](kato-rellich-perturbation-theorem.md)

## Proof depends on

- [Kato–Rellich perturbation theorem](kato-rellich-perturbation-theorem.md)

## Sources

- T. Kato, "Fundamental properties of Hamiltonian operators of Schrödinger type", *Transactions of the American Mathematical Society* 70 (1951), 195–211. https://doi.org/10.1090/S0002-9947-1951-0041010-X.
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis, Self-Adjointness*, Academic Press, 1975 (ISBN 978-0-12-585002-5).
- G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014. https://doi.org/10.1090/gsm/157, Chapter 11, §11.1, Theorem 11.1 (Kato).
