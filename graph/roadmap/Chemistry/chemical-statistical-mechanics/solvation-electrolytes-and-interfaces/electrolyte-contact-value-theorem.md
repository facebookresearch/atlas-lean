# Contact-Value Theorem for Charged Planar Walls

For an electrolyte of charged hard spheres against a uniformly charged hard planar wall, the total ionic contact density times $kT$ equals the bulk pressure plus the electrostatic term $2\pi\sigma^2/\varepsilon$, exactly.

Consider the primitive model: species $i=1,\dots,s$ of hard spheres with charges $q_i$ in a continuum solvent of dielectric constant $\varepsilon>0$ (Gaussian units, no dielectric discontinuity at the wall), at temperature $T>0$, confined to the half-space by a hard wall such that the center of an ion of species $i$ is restricted to $z\geq a_i$ with $a_i\geq 0$. The plane $z=0$ carries uniform surface charge density $\sigma\in\mathbb{R}$. Let $\rho_i(z)$ be the equilibrium density profiles in the thermodynamic limit, assume the bulk ($z\to\infty$) is electroneutral with pressure $p$, the system is globally neutral (the ions carry total charge $-\sigma$ per unit area), the contact values $\rho_i(a_i^+)=\lim_{z\downarrow a_i}\rho_i(z)$ exist, and the profiles and correlations approach bulk values fast enough that the force balance integrals converge. Then

$$
kT\sum_{i=1}^{s}\rho_i(a_i^+)=p+\frac{2\pi\sigma^2}{\varepsilon}.
$$

In Poisson-Boltzmann theory for point ions ($a_i=0$) with bulk concentrations $c_i$, $p=kT\sum_ic_i$ and $\rho_i(0)=c_ie^{-\beta q_i\psi_0}$ with wall potential $\psi_0$ and $\beta=1/(kT)$, so the theorem becomes $kT\sum_ic_i(e^{-\beta q_i\psi_0}-1)=2\pi\sigma^2/\varepsilon$; for a symmetric $z{:}z$ electrolyte of concentration $c$ and ionic charge $ze$ this is the Grahame relation

$$
\sigma=\sqrt{\frac{2\varepsilon kTc}{\pi}}\,\sinh\left(\frac{\beta ze\psi_0}{2}\right).
$$

## Context

The contact-value theorem is one of the few exact results for the electric double layer and is the standard benchmark for theories and simulations of electrolytes near electrodes. Its Poisson-Boltzmann specialization is the Grahame equation linking surface charge to surface potential.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof is a mechanical force balance on the wall: the hard-wall contact force per unit area is $kT\sum_i\rho_i(a_i^+)$, obtained from the first BGY equation for a hard-wall potential, and must balance the pressure transmitted by the bulk plus the electrostatic force on the surface charge. By global neutrality the field vanishes behind the wall and equals $4\pi\sigma/\varepsilon$ just in front of the charged plane, so the force on the sheet is $\sigma$ times the mean field $2\pi\sigma/\varepsilon$. The Grahame relation follows from $\cosh x-1=2\sinh^2(x/2)$ and choosing the root with the sign of $\psi_0$. Prerequisites are the BGY equation with a hard-wall boundary term, existence of the infinite-volume inhomogeneous state, and the Gauss law for planar charge distributions.

## Sources

- D. Henderson, L. Blum and J. L. Lebowitz, An exact formula for the contact value of the density profile of a system of charged hard spheres near a charged wall, J. Electroanal. Chem. 102 (1979) 315-319. [doi:10.1016/S0022-0728(79)80459-3](https://doi.org/10.1016/S0022-0728%2879%2980459-3)
