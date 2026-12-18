# Selection Rule for Pinned Generalized Pauli Constraints

If the natural occupation numbers of a pure fermionic state saturate a generalized Pauli constraint, then the state is annihilated by the corresponding one-body operator built from its natural orbitals, so only Slater determinants whose occupation pattern saturates the constraint can appear.

Let $d \ge N \ge 1$ be integers. For normalized $\Phi \in \bigwedge^N \mathbb{C}^d$ let $\gamma_{\Phi}$ be its one-particle reduced density matrix, defined by $\langle \phi, \gamma_{\Phi} \chi \rangle = \langle \Phi, a^{\dagger}(\chi) a(\phi) \Phi \rangle$, and let $\lambda(\Phi) = (\lambda_1, \dots, \lambda_d)$ be its eigenvalues in decreasing order. Let $\kappa_0, \kappa_1, \dots, \kappa_d \in \mathbb{R}$ and $\mathcal{D}(\lambda) = \kappa_0 + \sum_{i=1}^{d} \kappa_i \lambda_i$, and assume the generalized Pauli constraint

$$
\mathcal{D}(\lambda(\Phi)) \ge 0 \quad \text{for every normalized } \Phi \in \bigwedge\nolimits^N \mathbb{C}^d.
$$

Let $\Psi \in \bigwedge^N \mathbb{C}^d$ be normalized with nondegenerate occupations $\lambda_1 > \lambda_2 > \dots > \lambda_d$, let $\phi_1, \dots, \phi_d$ be orthonormal natural orbitals with $\gamma_{\Psi} \phi_i = \lambda_i \phi_i$, let $\hat{n}_i = a^{\dagger}(\phi_i) a(\phi_i)$, and define the one-body operator

$$
\hat{\mathcal{D}} = \kappa_0 + \sum_{i=1}^{d} \kappa_i \hat{n}_i \quad \text{on } \bigwedge\nolimits^N \mathbb{C}^d.
$$

If $\mathcal{D}(\lambda(\Psi)) = 0$ (pinning), then $\hat{\mathcal{D}} \Psi = 0$. Equivalently, in the expansion of $\Psi$ in the Slater determinants $\phi_{i_1} \wedge \dots \wedge \phi_{i_N}$ with $i_1 < \dots < i_N$, every determinant with nonzero coefficient satisfies $\kappa_0 + \sum_{s=1}^{N} \kappa_{i_s} = 0$.

## Context

Pinning of generalized Pauli constraints, as proposed by Schilling, Gross and Christandl, means that the one-particle picture alone forces a strong selection rule on the many-fermion wavefunction. The selection rule makes pinned or quasipinned states candidates for compact, physically motivated configuration expansions.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $\hat{\mathcal{D}}$ is diagonal in the determinant basis with eigenvalue $\kappa_0 + \sum_s \kappa_{i_s}$ on $\phi_{i_1} \wedge \dots \wedge \phi_{i_N}$, the two formulations agree, and $\langle \Psi, \hat{\mathcal{D}} \Psi \rangle = \mathcal{D}(\lambda(\Psi)) = 0$. Put $\Psi_t = (1 - t\hat{\mathcal{D}})\Psi / \lVert (1 - t\hat{\mathcal{D}})\Psi \rVert$ and $f(t) = \mathcal{D}(\lambda(\Psi_t)) \ge 0$, so $f$ has a minimum at $t = 0$. Because the occupations of $\Psi$ are simple, the ordered eigenvalues of $\gamma_{\Psi_t}$ are differentiable at $t = 0$ with $\lambda_i'(0) = \frac{d}{dt} \langle \phi_i, \gamma_{\Psi_t} \phi_i \rangle$ (first-order perturbation theory), so $f'(0) = \frac{d}{dt} \langle \Psi_t, \hat{\mathcal{D}} \Psi_t \rangle |_{t=0} = -2 \lVert \hat{\mathcal{D}} \Psi \rVert^2$, which forces $\hat{\mathcal{D}} \Psi = 0$. Prerequisites are one-particle reduced density matrices on exterior powers, differentiability of simple eigenvalues of smooth Hermitian matrix families with the first-order formula, and the elementary minimum argument; the degenerate-occupation case requires an additional argument and is not claimed here.

## Sources

- [C. Schilling, D. Gross and M. Christandl, Pinning of fermionic occupation numbers, Phys. Rev. Lett. 110 (2013) 040404](https://doi.org/10.1103/PhysRevLett.110.040404)
