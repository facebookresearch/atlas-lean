# Hellmann–Feynman theorem for molecular forces

The derivative of an eigenvalue with respect to a parameter equals the expectation value of the derivative of the Hamiltonian. For molecules, the force on each clamped nucleus is the classical electrostatic force exerted by the electron density and the other nuclei.

Part 1 (abstract). Let $H_0$ be self-adjoint on a dense domain $\mathcal D$ of a Hilbert space $\mathcal H$, let $I\subset\mathbb R$ be open, and let $V:I\to\mathcal B(\mathcal H)$ be bounded self-adjoint operators, differentiable at $\lambda_0\in I$ in operator norm, so $H(\lambda)=H_0+V(\lambda)$ is self-adjoint on $\mathcal D$. Suppose $H(\lambda)\psi(\lambda)=E(\lambda)\psi(\lambda)$ for $\lambda\in I$, with $\psi(\lambda)\in\mathcal D$, $\|\psi(\lambda)\|=1$ and $\psi(\lambda)\to\psi(\lambda_0)$ in $\mathcal H$ as $\lambda\to\lambda_0$. Then $E$ is differentiable at $\lambda_0$ and

$$E'(\lambda_0)=\braket{\psi(\lambda_0),V'(\lambda_0)\,\psi(\lambda_0)}.$$

Part 2 (molecular ground state). Use atomic units. For distinct nuclear positions $R=(R_1,\dots,R_K)\in(\mathbb R^3)^K$ with charges $Z_A>0$, let $H_e(R)$ be the clamped-nuclei electronic Hamiltonian of $N$ electrons and $E(R)=\inf\sigma(H_e(R))+\sum_{A<B}Z_AZ_B|R_A-R_B|^{-1}$. Suppose $\inf\sigma(H_e(R^0))$ is an eigenvalue, let $\psi$ be any normalized ground state at $R^0$ with one-electron density $\rho$ (normalized to $N$), and suppose $E$ is differentiable at $R^0$ (as when the ground state at $R^0$ is nondegenerate). Then, for each nucleus $A$,

$$-\nabla_{R_A}E(R^0)=Z_A\int_{\mathbb R^3}\rho(x)\,\frac{x-R^0_A}{|x-R^0_A|^{3}}\,dx+\sum_{B\ne A}Z_AZ_B\,\frac{R^0_A-R^0_B}{|R^0_A-R^0_B|^{3}}.$$

The integral converges absolutely because $\rho$ is bounded and integrable. At a degenerate level eigenvector branches can cross, and Part 1 then applies only to continuous eigenvector branches, which need not exist through the crossing.

## Context

Undergraduate/graduate quantum chemistry. Feynman's electrostatic theorem: once the electron density is known, nuclear forces are given by classical electrostatics. It underlies analytic gradients and geometry optimization on Born–Oppenheimer surfaces; for approximate wavefunctions that are not exact eigenfunctions, extra Pulay terms appear.

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)
- [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md)

## Proof depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)
- [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md)

## Expansion

Part 1: write $\psi_0=\psi(\lambda_0)$; since $H_0$ is symmetric on $\mathcal D$, $(E(\lambda)-E(\lambda_0))\braket{\psi_0,\psi(\lambda)}=\braket{\psi_0,(V(\lambda)-V(\lambda_0))\psi(\lambda)}$. Divide by $\lambda-\lambda_0$ and use $\braket{\psi_0,\psi(\lambda)}\to1$. Part 2: by the variational principle $E(R)\le f(R)$, where $f(R)=\braket{\psi,H_e(R)\psi}+\sum_{A<B}Z_AZ_B|R_A-R_B|^{-1}=E(R^0)-\sum_AZ_A\int\rho(x)\big(|x-R_A|^{-1}-|x-R^0_A|^{-1}\big)dx+\cdots$, with equality at $R^0$. The Newtonian potential of $\rho\in L^1\cap L^\infty$ is $C^1$, so $f$ is differentiable, and $f-E\ge0$ has a minimum at $R^0$, forcing $\nabla E(R^0)=\nabla f(R^0)$, which is the displayed formula. Needed: boundedness of densities of Coulomb eigenfunctions, $C^1$ regularity of Newtonian potentials of bounded integrable densities, and (for the parenthetical) real analyticity of a nondegenerate ground-state energy in $R$.

## Sources

- R. P. Feynman, *Forces in Molecules*, Physical Review 56 (1939) 340–343, <https://doi.org/10.1103/physrev.56.340>.
