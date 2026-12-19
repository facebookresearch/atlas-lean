# Adiabatic Connection Formula for Exchange-Correlation Energy

Along a coupling-constant path that keeps the ground-state density fixed, the exchange-correlation energy equals the coupling-averaged electron-electron repulsion minus the Hartree energy, that is, the Coulomb energy of the coupling-averaged exchange-correlation hole.

Fix $N$ and a density $n\ge0$ with $\int n=N$ and $\sqrt n\in H^1(\mathbb R^3)$. For $\lambda\in[0,1]$ let $F_\lambda[n]=\inf\{\langle\Psi|\hat T+\lambda\hat W|\Psi\rangle:\Psi\mapsto n\}$, the constrained search over normalized antisymmetric $N$-electron wavefunctions with density $n$, where $\hat W=\sum_{i<j}|\mathbf r_i-\mathbf r_j|^{-1}$. Assume: for every $\lambda\in[0,1]$ the infimum is attained by some $\Psi_\lambda$; for almost every $\lambda$ all minimizers share the same value $W(\lambda)=\langle\Psi_\lambda|\hat W|\Psi_\lambda\rangle$; and $\lambda\mapsto F_\lambda[n]$ is continuous on $[0,1]$. (When $n$ is the ground-state density of $\hat T+\lambda\hat W+\sum_iv_\lambda(\mathbf r_i)$ for each $\lambda$, with $v_1=v$ the physical potential and $v_0=v_s$ the Kohn-Sham potential, $\Psi_\lambda$ is that ground state.) Define $T_s[n]=F_0[n]$, the Hartree energy $U[n]=\tfrac12\iint n(\mathbf r)n(\mathbf r')|\mathbf r-\mathbf r'|^{-1}d\mathbf r\,d\mathbf r'$, and $E_{xc}[n]=F_1[n]-T_s[n]-U[n]$. Let $P_\lambda(\mathbf r,\mathbf r')$ be the spin-summed pair density of $\Psi_\lambda$, normalized so that $\langle\Psi_\lambda|\hat W|\Psi_\lambda\rangle=\tfrac12\iint P_\lambda|\mathbf r-\mathbf r'|^{-1}$, and define the hole $n^\lambda_{xc}$ by $P_\lambda(\mathbf r,\mathbf r')=n(\mathbf r)\big(n(\mathbf r')+n^\lambda_{xc}(\mathbf r,\mathbf r')\big)$ where $n(\mathbf r)>0$.

**Theorem.** Under these hypotheses,

$$
E_{xc}[n]=\int_0^1W(\lambda)\,d\lambda-U[n]=\frac12\iint\frac{n(\mathbf r)\,\bar n_{xc}(\mathbf r,\mathbf r')}{|\mathbf r-\mathbf r'|}\,d\mathbf r\,d\mathbf r',\qquad\bar n_{xc}=\int_0^1n^\lambda_{xc}\,d\lambda,
$$

and $\int\bar n_{xc}(\mathbf r,\mathbf r')\,d\mathbf r'=-1$ wherever $n(\mathbf r)>0$. In particular the correlation part of the kinetic energy, $T[n]-T_s[n]$, is absorbed into the coupling-constant average of the potential energy.

## Context

The adiabatic connection is the standard route from the exact functional to the exchange-correlation hole and underlies the construction of hybrid and many nonlocal functionals. It converts a kinetic plus potential quantity into a purely electrostatic one averaged over coupling strength.

## Depends on

None.

## Proof depends on

None.

## Expansion

$F_\lambda[n]$ is an infimum of affine functions of $\lambda$, hence concave; a concave function is differentiable except at countably many points, and at a differentiability point the derivative equals $W(\lambda)$ for any minimizer (a Hellmann-Feynman argument via the supporting lines $\lambda'\mapsto\langle\Psi_\lambda|\hat T+\lambda'\hat W|\Psi_\lambda\rangle$). Concave and continuous on $[0,1]$ implies absolutely continuous, so $F_1-F_0=\int_0^1W(\lambda)\,d\lambda$, and subtracting $U$ gives the first identity. The second follows from the pair-density representation of $\langle\hat W\rangle$ and the definition of $n^\lambda_{xc}$; the sum rule follows from $\int P_\lambda(\mathbf r,\mathbf r')\,d\mathbf r'=(N-1)n(\mathbf r)$. Prerequisites are existence of constrained-search minimizers, the a.e. differentiability and absolute continuity of concave functions, and the reduced pair-density formalism for antisymmetric wavefunctions.

## Sources

- O. Gunnarsson and B. I. Lundqvist, Exchange and correlation in atoms, molecules, and solids by the spin-density-functional formalism, Phys. Rev. B 13 (1976) 4274-4298. [doi:10.1103/PhysRevB.13.4274](https://doi.org/10.1103/PhysRevB.13.4274)
- D. C. Langreth and J. P. Perdew, The exchange-correlation energy of a metallic surface, Solid State Commun. 17 (1975) 1425-1429. [doi:10.1016/0038-1098(75)90618-3](https://doi.org/10.1016/0038-1098%2875%2990618-3)
