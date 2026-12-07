# Fixed-node variational upper-bound theorem

The ground-state energy $E_0^{\mathrm{FN}}(\psi_T)$ of the fixed-node effective Hamiltonian satisfies $E_0 \le E_0^{\mathrm{FN}}(\psi_T) \le \langle \psi_T | H | \psi_T \rangle / \langle \psi_T | \psi_T \rangle$, so fixed-node QMC is variational and never worse than the trial VMC energy.

Let $H$ be a real symmetric Hamiltonian on $\mathcal{H} \cong \mathbb{R}^\Omega$ with exact ground-state energy $E_0$, let $\psi_T \in \mathbb{R}^\Omega$ satisfy $\psi_T(x) \ne 0$ for all $x \in \Omega$, and let $H_{\mathrm{FN}}(\psi_T)$ be the lattice fixed-node effective Hamiltonian with parameter $\gamma \ge 0$ and ground-state energy $E_0^{\mathrm{FN}}(\psi_T)$.

1. (Positive semidefiniteness of the fixed-node remainder) The difference operator $\Delta H := H_{\mathrm{FN}}(\psi_T) - H$ is positive semidefinite: for every $\phi \in \mathbb{R}^\Omega$,

$$
\langle \phi | \bigl(H_{\mathrm{FN}}(\psi_T) - H\bigr) | \phi \rangle = \frac{1 + \gamma}{2} \sum_{\substack{x, y \in \Omega : \\ s_{xy}(\psi_T) > 0}} |H_{xy}| \left|\frac{\psi_T(y)}{\psi_T(x)}\right| \left(\phi(x) - \frac{\psi_T(x)}{\psi_T(y)} \phi(y)\right)^2 \ge 0.
$$

2. (Two-sided variational sandwich) Consequently,

$$
E_0 \le E_0^{\mathrm{FN}}(\psi_T) \le \frac{\langle \psi_T | H | \psi_T \rangle}{\langle \psi_T | \psi_T \rangle}.
$$

Moreover, $\Delta H \psi_T = 0$ holds for every nowhere-vanishing $\psi_T$ (because $\phi = \psi_T$ annihilates every pair term in $\Delta H$), so whenever $\psi_T$ is an exact ground state of $H$, $H_{\mathrm{FN}}(\psi_T) \psi_T = H \psi_T = E_0 \psi_T$ and $E_0^{\mathrm{FN}}(\psi_T) = E_0$.

## Proof sketch

For each unordered sign-violating pair $\{x, y\}$ with $s_{xy} = \psi_T(x) H_{xy} \psi_T(y) > 0$, the $2 \times 2$ contribution to $\Delta H = H_{\mathrm{FN}} - H$ is $(1 + \gamma) H_{xy} \begin{pmatrix} \psi_T(y)/\psi_T(x) & -1 \\ -1 & \psi_T(x)/\psi_T(y) \end{pmatrix}$. Since $\psi_T(x) H_{xy} \psi_T(y) > 0$, the matrix is rank-$1$ positive semidefinite and annihilates $(\psi_T(x), \psi_T(y))^\top$. Summing over all sign-violating pairs yields $\Delta H \succeq 0$ and $\Delta H \psi_T = 0$. Therefore $E_0 \le \langle \phi_0^{\mathrm{FN}} | H | \phi_0^{\mathrm{FN}} \rangle \le E_0^{\mathrm{FN}} \le \frac{\langle \psi_T | H_{\mathrm{FN}} | \psi_T \rangle}{\|\psi_T\|_2^2} = \frac{\langle \psi_T | H | \psi_T \rangle}{\|\psi_T\|_2^2}$.

## Depends on

- [Lattice fixed-node effective Hamiltonian for QMC](fixed-node-effective-hamiltonian.md)
- [VMC variational upper bound and zero-variance principle](../qmc-worldline-and-projector-algorithms/vmc-variational-upper-bound-and-zero-variance-principle.md)
- [Ground energy of a Hermitian matrix](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/ground-energy.md)

## Proof depends on

- [Lattice fixed-node effective Hamiltonian for QMC](fixed-node-effective-hamiltonian.md)
- [VMC variational upper bound and zero-variance principle](../qmc-worldline-and-projector-algorithms/vmc-variational-upper-bound-and-zero-variance-principle.md)
- [Ground energy of a Hermitian matrix](../../../../TheoryOfComputation/randomized-and-quantum-complexity/local-hamiltonian-problem/ground-energy.md)

## Sources

- D. F. B. ten Haaf, H. J. M. van Bemmel, J. M. J. van Leeuwen, W. van Saarloos, and D. M. Ceperley, *Proof for an upper bound in fixed-node Monte Carlo for lattice fermions*, Physical Review B 51(19) (1995), 13039–13045, §II, Eq. (14)–(20), [DOI:10.1103/PhysRevB.51.13039](https://doi.org/10.1103/PhysRevB.51.13039).
- P. J. Reynolds, D. M. Ceperley, B. J. Alder, and W. A. Lester, *Fixed-node quantum Monte Carlo for molecules*, Journal of Chemical Physics 77(11) (1982), 5593–5603, §II.C, [DOI:10.1063/1.443766](https://doi.org/10.1063/1.443766).
