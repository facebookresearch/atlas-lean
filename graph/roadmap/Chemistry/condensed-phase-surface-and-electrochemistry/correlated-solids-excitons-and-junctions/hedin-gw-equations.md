# Hedin Equations for the Many-Electron Self-Energy

The exact one-electron Green's function, self-energy, screened interaction, polarization and vertex of an interacting electron system satisfy Hedin's closed set of five coupled functional equations; setting the vertex to the identity gives the GW approximation.

Use units $\hbar=1$ and collective labels $1=(\mathbf r_1,\sigma_1,t_1)$, with $\int d1$ meaning spatial integration, spin summation and time integration, and $1^{+}=(\mathbf r_1,\sigma_1,t_1+0^{+})$. Let $G$ be the time-ordered one-electron Green's function of an interacting electron system with bare Coulomb interaction $v(1,2)=\delta(t_1-t_2)/|\mathbf r_1-\mathbf r_2|$, and let $G_0$ be the Green's function in the Hartree potential. Following Schwinger, introduce a local external potential $\phi$, regard $G$, the self-energy $\Sigma$ and all derived quantities as functionals of $\phi$, and evaluate at $\phi=0$. Define the polarization $P$, the screened interaction $W$ and the vertex $\Gamma$ through the response of the total potential, and assume that all functional derivatives below exist.

**Theorem.** These quantities satisfy

$$
G(1,2)=G_0(1,2)+\int G_0(1,3)\,\Sigma(3,4)\,G(4,2)\,d3\,d4 ,
$$

$$
\Sigma(1,2)=i\int G(1,3)\,\Gamma(3,2;4)\,W(4,1^{+})\,d3\,d4 ,
$$

$$
W(1,2)=v(1,2)+\int v(1,3)\,P(3,4)\,W(4,2)\,d3\,d4 ,
$$

$$
P(1,2)=-i\int G(1,3)\,G(4,1^{+})\,\Gamma(3,4;2)\,d3\,d4 ,
$$

$$
\Gamma(1,2;3)=\delta(1,2)\,\delta(1,3)+\int\frac{\delta\Sigma(1,2)}{\delta G(4,5)}\,G(4,6)\,G(7,5)\,\Gamma(6,7;3)\,d4\,d5\,d6\,d7 .
$$

Replacing $\Gamma(1,2;3)$ by $\delta(1,2)\delta(1,3)$ gives the GW approximation $\Sigma(1,2)=iG(1,2)W(2,1^{+})$ with $P(1,2)=-iG(1,2)G(2,1^{+})$, the first term of the expansion of $\Sigma$ in powers of the screened interaction $W$ rather than $v$.

## Context

Hedin's equations are the foundation of many-body perturbation theory for quasiparticle band structures, ionization energies and electron affinities of molecules and solids; the GW approximation derived from them is the standard method for band gaps beyond density-functional theory.

## Depends on

None.

## Proof depends on

None.

## Expansion

The equation of motion of $G$ in the presence of $\phi$ contains the two-particle Green's function, which Schwinger's identity rewrites as a functional derivative $\delta G/\delta\phi$. Changing variables from $\phi$ to the total (Hartree-dressed) potential by the chain rule introduces the inverse dielectric function, hence $W$ and $P$, and the identity $\delta G^{-1}/\delta V=-\Gamma$ defines the vertex. Differentiating Dyson's equation $G^{-1}=G_0^{-1}-\Sigma$ and using $\delta G=-G\,\delta G^{-1}G$ gives the Bethe–Salpeter-type equation for $\Gamma$. Prerequisites are the Schwinger functional-derivative calculus for time-ordered Green's functions, a precise distributional framework for the kernels, invertibility of the dielectric operator, and the chain rule for functionals; the identities are exact only at this formal level and are rigorous order by order in perturbation theory.

## Sources

- L. Hedin, New method for calculating the one-particle Green's function with application to the electron-gas problem, Phys. Rev. 139 (1965) A796–A823. [doi:10.1103/PhysRev.139.A796](https://doi.org/10.1103/PhysRev.139.A796)
