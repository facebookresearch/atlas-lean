# Pulay Basis-Set Force Theorem

For a self-consistent-field energy in a basis that moves with the nuclei, the exact nuclear gradient is the Hellmann-Feynman force plus basis-derivative terms that include the energy-weighted density-matrix contraction with the overlap derivative.

Consider closed-shell restricted Hartree-Fock with $n$ real basis functions $\chi_\mu(\mathbf{r}; R)$ depending smoothly on a real nuclear coordinate $R$ in an open interval $J$, with positive-definite overlap matrix $S_{\mu\nu}(R) = \langle \chi_\mu | \chi_\nu \rangle$, core-Hamiltonian matrix $h_{\mu\nu}(R)$, two-electron integrals $(\mu\nu|\lambda\sigma)(R)$ in chemists' notation, and nuclear repulsion $V_{\mathrm{nn}}(R)$; all are $C^1$ in $R$. For $N_{\mathrm{occ}}$ doubly occupied orbitals with real coefficient matrix $C \in \mathbb{R}^{n \times N_{\mathrm{occ}}}$ satisfying $C^{\mathsf{T}} S C = I$, put $D = 2CC^{\mathsf{T}}$ and

$$
E(R, C) = \sum_{\mu\nu} D_{\mu\nu} h_{\mu\nu} + \frac{1}{2} \sum_{\mu\nu\lambda\sigma} D_{\mu\nu} D_{\lambda\sigma} \Big[ (\mu\nu|\lambda\sigma) - \tfrac{1}{2} (\mu\lambda|\nu\sigma) \Big] + V_{\mathrm{nn}} .
$$

Assume $R \mapsto C(R)$ is $C^1$ and that for each $R$ the canonical Roothaan-Hall equations $F(R)C(R) = S(R)C(R)\varepsilon(R)$ hold with Fock matrix $F_{\mu\nu} = h_{\mu\nu} + \sum_{\lambda\sigma} D_{\lambda\sigma} \big[ (\mu\nu|\lambda\sigma) - \tfrac{1}{2} (\mu\lambda|\nu\sigma) \big]$ and $\varepsilon = \mathrm{diag}(\varepsilon_1,\dots,\varepsilon_{N_{\mathrm{occ}}})$. Define the energy-weighted density matrix $W_{\mu\nu} = 2 \sum_{i} \varepsilon_i C_{\mu i} C_{\nu i}$.

**Theorem.** With superscript $R$ denoting the partial derivative with respect to $R$ at fixed $C$,

$$
\frac{d}{dR} E(R, C(R)) = \sum_{\mu\nu} D_{\mu\nu} h_{\mu\nu}^{R} + \frac{1}{2} \sum_{\mu\nu\lambda\sigma} D_{\mu\nu} D_{\lambda\sigma} \Big[ (\mu\nu|\lambda\sigma)^{R} - \tfrac{1}{2} (\mu\lambda|\nu\sigma)^{R} \Big] - \sum_{\mu\nu} W_{\mu\nu} S_{\mu\nu}^{R} + V_{\mathrm{nn}}^{R} .
$$

Each integral derivative splits into an operator part, giving the Hellmann-Feynman force $\langle \Phi | \partial H / \partial R | \Phi \rangle$ of the Hartree-Fock determinant $\Phi$, and a basis-function part. The Pulay correction is the sum of the basis-function parts and the term $-\sum W_{\mu\nu} S_{\mu\nu}^{R}$. If the basis functions do not depend on $R$, then $S^{R} = 0$, every basis-function part vanishes, and the gradient equals the Hellmann-Feynman force.

## Context

Molecular basis sets are nucleus-centered, so the Hellmann-Feynman theorem alone gives wrong forces; this formula is the basis of every analytic Hartree-Fock gradient and of geometry optimization in quantum chemistry. The orbital response drops out entirely, leaving only the overlap-derivative term.

## Depends on

None.

## Proof depends on

None.

## Expansion

The chain rule gives $dE/dR = \partial_R E + \sum_{\mu i} (\partial E / \partial C_{\mu i}) C_{\mu i}^{R}$, and one checks $\partial E / \partial C_{\mu i} = 4 (FC)_{\mu i} = 4 (SC\varepsilon)_{\mu i}$. Differentiating the constraint $C^{\mathsf{T}} S C = I$ gives $C^{\mathsf{T}} S C^{R} + (C^{R})^{\mathsf{T}} S C = -C^{\mathsf{T}} S^{R} C$, so the response term equals $-2 \sum_i \varepsilon_i (C^{\mathsf{T}} S^{R} C)_{ii} = -\sum W_{\mu\nu} S^{R}_{\mu\nu}$. A fully rigorous proof requires the Roothaan-Hall Fock matrix as a derivative of the energy in the density, the symmetry of $S$ and of the integral tensors, differentiability of the converged coefficients (from the implicit-function theorem at a solution with invertible orbital Hessian), and the splitting of integral derivatives into operator and basis-function parts.

## Sources

- [P. Pulay, Ab initio calculation of force constants and equilibrium geometries in polyatomic molecules I. Theory, Mol. Phys. 17 (1969) 197-204](https://doi.org/10.1080/00268976900100941)
