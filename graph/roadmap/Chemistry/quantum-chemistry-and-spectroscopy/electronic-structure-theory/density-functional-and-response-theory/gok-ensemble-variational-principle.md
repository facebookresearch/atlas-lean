# Gross-Oliveira-Kohn Ensemble Variational Principle

For nonincreasing nonnegative weights, the weighted sum of expectation values over any orthonormal family is at least the same weighted sum of the lowest eigenvalues, with equality for the eigenvectors; this yields a Hohenberg-Kohn theorem for weighted ensemble densities.

Let $\hat H$ be a self-adjoint operator on a Hilbert space $\mathcal H$, bounded below, whose lowest eigenvalues $E_1\le E_2\le\dots\le E_M$ (counted with multiplicity) lie below the bottom of its essential spectrum, with orthonormal eigenvectors $\psi_1,\dots,\psi_M$. Let $w_1\ge w_2\ge\dots\ge w_M\ge0$.

**Theorem.** (a) For every orthonormal family $\phi_1,\dots,\phi_M$ in the form domain of $\hat H$,

$$
\sum_{i=1}^Mw_i\langle\phi_i,\hat H\phi_i\rangle\ \ge\ \sum_{i=1}^Mw_iE_i,
$$

with equality when $\phi_i=\psi_i$ for all $i$. For equal weights this is Theophilou's subspace principle $\operatorname{Tr}(P\hat H)\ge E_1+\dots+E_M$ for rank-$M$ orthogonal projections $P$.

(b) (Ensemble Hohenberg-Kohn) Let $\hat H_v=\hat T+\hat W+\sum_iv(\mathbf r_i)$ be an $N$-electron Hamiltonian and assume $w_1>w_2>\dots>w_M>0$ and that $E_1<E_2<\dots<E_M<E_{M+1}$ are simple discrete eigenvalues of $\hat H_v$. Let $v'$ be another potential and $\psi'_1,\dots,\psi'_M$ orthonormal eigenvectors of $\hat H_{v'}$ for its $M$ lowest eigenvalues, and define ensemble densities $n_w=\sum_iw_in_{\psi_i}$ and $n'_w=\sum_iw_in_{\psi'_i}$. Assume $\int|v-v'|\,n_w<\infty$ and $\int|v-v'|\,n'_w<\infty$, and that eigenfunctions of $\hat H_v$ do not vanish on sets of positive measure (unique continuation). If $n_w=n'_w$, then $v-v'$ is constant almost everywhere.

## Context

The weighted principle makes excited-state energies accessible through ground-state-like variational ensemble functionals, and it is the basis of ensemble density functional theory for excitations. The strict ordering of weights and the gap below $E_{M+1}$ are what turn the inequality into a uniqueness statement.

## Depends on

None.

## Proof depends on

None.

## Expansion

Abel summation writes $\sum_iw_ia_i=\sum_{k=1}^M(w_k-w_{k+1})\sum_{i\le k}a_i$ with $w_{M+1}=0$ and nonnegative coefficients, so (a) reduces to the Ky Fan inequality $\sum_{i\le k}\langle\phi_i,\hat H\phi_i\rangle\ge\sum_{i\le k}E_i$, itself a consequence of the min-max principle. For (b), equal ensemble densities and (a) applied to both Hamiltonians give that the $v'$-ensemble also attains the $v$-minimum; under strictly decreasing weights and simple eigenvalues, equality in every Ky Fan step forces $\operatorname{span}\{\psi'_1,\dots,\psi'_k\}=\operatorname{span}\{\psi_1,\dots,\psi_k\}$ for each $k$, so $\psi'_1$ is an eigenvector of both Hamiltonians. Subtracting the eigenvalue equations gives $(v-v')\psi'_1=(E-E')\psi'_1$ as a multiplication identity, and unique continuation makes $v-v'$ constant. Prerequisites are min-max for semibounded operators, the Ky Fan equality case, and unique continuation for Schrödinger operators with Coulomb-type potentials.

## Sources

- E. K. U. Gross, L. N. Oliveira and W. Kohn, Rayleigh-Ritz variational principle for ensembles of fractionally occupied states, Phys. Rev. A 37 (1988) 2805-2808. [doi:10.1103/PhysRevA.37.2805](https://doi.org/10.1103/PhysRevA.37.2805)
- A. K. Theophilou, The energy density functional formalism for excited states, J. Phys. C 12 (1979) 5419-5430. [doi:10.1088/0022-3719/12/24/013](https://doi.org/10.1088/0022-3719/12/24/013)
