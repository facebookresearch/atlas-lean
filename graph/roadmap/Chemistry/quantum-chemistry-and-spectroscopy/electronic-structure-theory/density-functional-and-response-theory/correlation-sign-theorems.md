# Sign Theorems for Correlation Energy and Correlation Kinetic Energy

For a density that is the ground-state density of a nondegenerate noninteracting system, the exact correlation energy is nonpositive and the correlation kinetic energy is nonnegative, both by comparing the interacting constrained-search minimizer with the Kohn-Sham determinant.

Let $n\ge0$ with $\int n=N$ and $\sqrt n\in H^1(\mathbb R^3)$. Assume $n$ is noninteracting pure-state $v$-representable: there is a potential $v_s$ such that $\hat T+\sum_iv_s(\mathbf r_i)$ has a nondegenerate $N$-electron ground state $\Phi$, a Slater determinant, with density $n$, and $\int|v_s|\,n<\infty$. Let $F[n]=\inf\{\langle\Psi|\hat T+\hat W|\Psi\rangle:\Psi\mapsto n\}$ be the Levy-Lieb constrained search over antisymmetric $N$-electron wavefunctions with density $n$, and assume it is attained by some $\Psi_n$. Define $T_s[n]=\langle\Phi|\hat T|\Phi\rangle$, $T[n]=\langle\Psi_n|\hat T|\Psi_n\rangle$, $T_c[n]=T[n]-T_s[n]$, $U[n]$ the Hartree energy, $E_x[n]=\langle\Phi|\hat W|\Phi\rangle-U[n]$, and

$$
E_c[n]=F[n]-T_s[n]-U[n]-E_x[n]=F[n]-\langle\Phi|\hat T+\hat W|\Phi\rangle .
$$

**Theorem.** (a) $T_s[n]=\min\{\langle\Psi|\hat T|\Psi\rangle:\Psi\mapsto n\}$, the minimum being over all antisymmetric wavefunctions, not only determinants. (b) $E_c[n]\le0$. (c) $T_c[n]\ge0$, and this holds for every minimizer $\Psi_n$.

## Context

These signs are basic exact constraints: correlation always lowers the energy below its exchange-only value, while it raises the kinetic energy above the Kohn-Sham value. Approximate functionals that violate either sign are flagged as unphysical.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (a), any antisymmetric $\Psi$ with density $n$ is a trial state for the noninteracting Hamiltonian, so $\langle\Psi|\hat T|\Psi\rangle+\int v_sn\ge\langle\Phi|\hat T|\Phi\rangle+\int v_sn$, and the potential terms cancel because both densities equal $n$. For (b), $\Phi$ has density $n$ and is therefore admissible in the constrained search defining $F[n]$, so $F[n]\le\langle\Phi|\hat T+\hat W|\Phi\rangle$. For (c), apply (a) to $\Psi=\Psi_n$. Prerequisites are the Levy-Lieb constrained-search functional with existence of minimizers, the Rayleigh-Ritz principle for the noninteracting Hamiltonian, and the identification of potential-energy expectation values with $\int v_sn$.

## Sources

- M. Levy and J. P. Perdew, Hellmann-Feynman, virial, and scaling requisites for the exact universal density functionals, Phys. Rev. A 32 (1985) 2010-2021. [doi:10.1103/PhysRevA.32.2010](https://doi.org/10.1103/PhysRevA.32.2010)
- R. G. Parr and W. Yang, Density-Functional Theory of Atoms and Molecules, Oxford Univ. Press (1989), Ch. 8. [doi:10.1093/oso/9780195092769.001.0001](https://doi.org/10.1093/oso/9780195092769.001.0001)
