# Self-adjointness of the free and Coulomb Dirac Hamiltonians

The free Dirac operator $H_0 = -i\alpha \cdot \nabla + m\beta$ is self-adjoint on $H^1(\mathbb{R}^3; \mathbb{C}^4)$ with spectrum $(-\infty, -m] \cup [m, \infty)$, and $H_0 - \gamma/|x|$ remains self-adjoint on $H^1$ for $|\gamma| < 1/2$.

Work in natural units $\hbar = c = 1$ with mass $m \ge 0$ and Hermitian $4 \times 4$ Dirac matrices $\alpha_1, \alpha_2, \alpha_3, \beta \in M_4(\mathbb{C})$ satisfying $\alpha_j \alpha_k + \alpha_k \alpha_j = 2\delta_{jk} I_4$, $\alpha_j \beta + \beta \alpha_j = 0$, and $\beta^2 = I_4$. On $\mathcal{H} = L^2(\mathbb{R}^3; \mathbb{C}^4)$, define the free Dirac operator $H_0$ on $D(H_0) = H^1(\mathbb{R}^3; \mathbb{C}^4)$ by

$$
H_0 = -i \sum_{j=1}^3 \alpha_j \partial_j + m\beta.
$$

**Theorem (Self-adjointness of free and Coulomb Dirac operators).**

1. **Free Dirac operator:** Under the Fourier transform, $H_0$ is unitarily equivalent to multiplication by the Hermitian matrix $h_0(p) = \alpha \cdot p + m\beta$ with eigenvalues $\pm \sqrt{|p|^2 + m^2}$. Hence $H_0$ is self-adjoint on $H^1(\mathbb{R}^3; \mathbb{C}^4)$, essentially self-adjoint on $C_c^\infty(\mathbb{R}^3; \mathbb{C}^4)$, satisfies $\|H_0 \psi\|^2 = \|\nabla\psi\|^2 + m^2\|\psi\|^2$, and has purely absolutely continuous spectrum

$$
\sigma(H_0) = (-\infty, -m] \cup [m, \infty).
$$

2. **Kato–Rellich Coulomb regime ($|\gamma| < 1/2$):** By the three-dimensional Hardy inequality $\||x|^{-1}\psi\|_{L^2} \le 2\|\nabla\psi\|_{L^2}$ on $H^1(\mathbb{R}^3; \mathbb{C}^4)$, the Coulomb potential $V(x) = -\gamma/|x|$ ($\gamma \in \mathbb{R}$) satisfies $\|V\psi\| \le 2|\gamma|\,\|H_0\psi\|$. Therefore, whenever $|\gamma| < \frac{1}{2}$, the Coulomb Dirac Hamiltonian $H = H_0 - \gamma/|x|$ is self-adjoint on $H^1(\mathbb{R}^3; \mathbb{C}^4)$ and essentially self-adjoint on $C_c^\infty(\mathbb{R}^3; \mathbb{C}^4)$.

Unlike the nonrelativistic Schrödinger Hamiltonian, $H_0$ is unbounded both above and below. Refined analysis extends essential self-adjointness on $C_c^\infty(\mathbb{R}^3 \setminus \{0\}; \mathbb{C}^4)$ to $|\gamma| \le \frac{\sqrt{3}}{2}$, and a unique distinguished self-adjoint extension with finite kinetic-energy form domain $H^{1/2}(\mathbb{R}^3; \mathbb{C}^4)$ exists for $|\gamma| < 1$.

## Depends on

- [Kato–Rellich perturbation theorem](kato-rellich-perturbation-theorem.md)
- [Energy spectrum of the free Dirac Hamiltonian](../../quantum-theory-and-statistics/dirac-electron/energy-spectrum-of-the-free-dirac-hamiltonian.md)

## Proof depends on

- [Kato–Rellich perturbation theorem](kato-rellich-perturbation-theorem.md)
- [Energy spectrum of the free Dirac Hamiltonian](../../quantum-theory-and-statistics/dirac-electron/energy-spectrum-of-the-free-dirac-hamiltonian.md)

## Sources

- B. Thaller, *The Dirac Equation*, Texts and Monographs in Physics, Springer, 1992. https://doi.org/10.1007/978-3-662-02753-0, Chapter 1, Theorem 1.1, and Chapter 4, §4.3.1, Theorem 4.4 (self-adjointness of free and Coulomb Dirac operators).
- T. Kato, *Perturbation Theory for Linear Operators*, 2nd ed., Classics in Mathematics, Springer, 1995. https://doi.org/10.1007/978-3-642-66282-9, Chapter V, §5.4, Theorem 5.10 (Hardy inequality and Kato–Rellich for the Coulomb Dirac operator).
