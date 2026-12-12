# Quantum molecular virial theorem

For a molecular ground state with clamped nuclei, twice the mean kinetic energy plus the mean potential energy equals minus the nuclear virial of the energy gradient, $2\langle T\rangle+\langle V\rangle=-\sum_AR_A\cdot\nabla_{R_A}E$. At equilibrium geometry this gives $E=-\langle T\rangle=\frac12\langle V\rangle$.

Use atomic units. For distinct nuclear positions $R=(R_1,\dots,R_K)$ with charges $Z_A>0$ and $N$ electrons, let $T=-\frac12\sum_{i=1}^N\Delta_{x_i}$ and let

$$V_R=-\sum_{i=1}^{N}\sum_{A=1}^{K}\frac{Z_A}{|x_i-R_A|}+\sum_{1\le i<j\le N}\frac{1}{|x_i-x_j|}+\sum_{1\le A<B\le K}\frac{Z_AZ_B}{|R_A-R_B|},$$

so that $H(R)=T+V_R$ is the clamped-nuclei Hamiltonian including nuclear repulsion, self-adjoint on $H^2$ (with spin and antisymmetry, as in the clamped-nuclei setting). Let $E(R)=\inf\sigma(H(R))$. Suppose that at $R$ the energy $E(R)$ is an eigenvalue with normalized eigenfunction $\psi$, and that $E$ is differentiable at $R$. Then

$$2\braket{\psi,T\psi}+\braket{\psi,V_R\psi}=-\sum_{A=1}^{K}R_A\cdot\nabla_{R_A}E(R).$$

Consequently $\braket{\psi,T\psi}=-E(R)-\sum_AR_A\cdot\nabla_{R_A}E(R)$ and $\braket{\psi,V_R\psi}=2E(R)+\sum_AR_A\cdot\nabla_{R_A}E(R)$. At a critical point of $E$ (an equilibrium or transition-state geometry) $2\braket{T}=-\braket{V}$ and $E=-\braket{T}$. For a single atom ($K=1$) the right side vanishes identically, because $E$ does not depend on $R_1$. The right side is unchanged by translating all nuclei, since $\sum_A\nabla_{R_A}E=0$.

## Context

Undergraduate/graduate quantum chemistry. The molecular virial theorem relates the kinetic and potential energy partition to the slope of the potential energy curve: in a diatomic molecule with internuclear distance $R$ the right side is $-R\,E'(R)$, so $\langle T\rangle<-E$ where the potential curve is attractive ($E'(R)>0$) and $\langle T\rangle>-E$ on the repulsive wall ($E'(R)<0$). It follows from the homogeneity of degree $-1$ of all Coulomb interactions under simultaneous scaling of electronic and nuclear coordinates.

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)
- [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md)

## Proof depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)
- [Born–Oppenheimer potential energy surface](../molecular-hamiltonian-and-born-oppenheimer/born-oppenheimer-potential-energy-surface.md)

## Expansion

For $\gamma>0$ let $\psi_\gamma(x)=\gamma^{3N/2}\psi(\gamma x)$, a normalized function in the domain. Coulomb homogeneity gives $\braket{\psi_\gamma,T\psi_\gamma}=\gamma^2\braket{T}$ and $\braket{\psi_\gamma,V_{R/\gamma}\psi_\gamma}=\gamma\braket{\psi,V_R\psi}$. By the variational principle, $E(R/\gamma)\le g(\gamma)=\gamma^2\braket{T}+\gamma\braket{V_R}$, with equality at $\gamma=1$. Hence $g(\gamma)-E(R/\gamma)$ has a minimum at $\gamma=1$, and since both terms are differentiable there, $g'(1)=\frac{d}{d\gamma}E(R/\gamma)|_{\gamma=1}=-\sum_AR_A\cdot\nabla_{R_A}E(R)$, which is the claim. Excited states satisfy the analogous identity with the Hellmann–Feynman force expectations in place of $\nabla E$; this requires the rigorous virial identity for eigenfunctions via the dilation generator. Needed: unitary dilations on $L^2(\mathbb R^{3N})$, the scaling of the Coulomb Hamiltonian, and the variational characterization of the ground-state energy.

## Sources

- V. Fock, *Bemerkung zum Virialsatz*, Zeitschrift für Physik 63 (1930) 855–858, <https://doi.org/10.1007/bf01339281>.
- J. C. Slater, *The Virial and Molecular Structure*, The Journal of Chemical Physics 1 (1933) 687–691, <https://doi.org/10.1063/1.1749227>.
- Per-Olov Löwdin, *Scaling problem, virial theorem, and connected relations in quantum mechanics*, Journal of Molecular Spectroscopy 3 (1959) 46–66, <https://doi.org/10.1016/0022-2852(59)90006-2>.
