# Levy-Perdew Exchange Uniform-Scaling Law

Under uniform coordinate scaling of the density by a factor $\gamma>0$, the exact exchange energy scales linearly in $\gamma$ and the noninteracting kinetic energy scales quadratically, both inherited from scaling the Kohn-Sham determinant.

Let $n\ge0$ with $\int n=N$ and $\sqrt n\in H^1(\mathbb R^3)$, and for $\gamma>0$ let $n_\gamma(\mathbf r)=\gamma^3n(\gamma\mathbf r)$, so $\int n_\gamma=N$. Define $T_s[n]=\inf\{\langle\Phi|\hat T|\Phi\rangle:\Phi\mapsto n\}$ over $N$-electron Slater determinants with density $n$ (spin variables included), and assume the infimum is attained by a unique determinant $\Phi_n$ up to phase. Define the exact exchange energy $E_x[n]=\langle\Phi_n|\hat W|\Phi_n\rangle-U[n]$, where $\hat W=\sum_{i<j}|\mathbf r_i-\mathbf r_j|^{-1}$ and $U[n]=\tfrac12\iint n(\mathbf r)n(\mathbf r')|\mathbf r-\mathbf r'|^{-1}$.

**Theorem.** For every $\gamma>0$, the minimizer for $n_\gamma$ exists and is unique, namely the scaled determinant $(\Phi_n)_\gamma(\mathbf x_1,\dots,\mathbf x_N)=\gamma^{3N/2}\Phi_n(\gamma\mathbf r_1,\sigma_1,\dots,\gamma\mathbf r_N,\sigma_N)$, and

$$
T_s[n_\gamma]=\gamma^2\,T_s[n],\qquad E_x[n_\gamma]=\gamma\,E_x[n],\qquad U[n_\gamma]=\gamma\,U[n].
$$

## Context

These homogeneity relations are among the most widely enforced exact constraints in the design of density functional approximations: any exchange functional must be homogeneous of degree one under uniform scaling, which fixes the familiar $n^{4/3}$ form of local exchange.

## Depends on

None.

## Proof depends on

None.

## Expansion

The map $\Phi\mapsto\Phi_\gamma$ is a unitary bijection of the $N$-electron space that sends determinants to determinants (it scales each orbital as $\phi\mapsto\gamma^{3/2}\phi(\gamma\,\cdot)$) and sends wavefunctions of density $n$ exactly to those of density $n_\gamma$. A change of variables gives $\langle\Phi_\gamma|\hat T|\Phi_\gamma\rangle=\gamma^2\langle\Phi|\hat T|\Phi\rangle$ and $\langle\Phi_\gamma|\hat W|\Phi_\gamma\rangle=\gamma\langle\Phi|\hat W|\Phi\rangle$, using the homogeneity of degree $-2$ of the Laplacian and $-1$ of the Coulomb kernel. Hence the infimum for $n_\gamma$ is $\gamma^2$ times that for $n$, attained exactly at $(\Phi_n)_\gamma$, and the exchange and Hartree identities follow by the same substitution. Prerequisites are the dilation unitary on antisymmetric $L^2$ with its action on Slater determinants, the scaling of kinetic and Coulomb quadratic forms, and the $H^1$ characterization of determinant-representable densities.

## Sources

- M. Levy and J. P. Perdew, Hellmann-Feynman, virial, and scaling requisites for the exact universal density functionals, Phys. Rev. A 32 (1985) 2010-2021. [doi:10.1103/PhysRevA.32.2010](https://doi.org/10.1103/PhysRevA.32.2010)
