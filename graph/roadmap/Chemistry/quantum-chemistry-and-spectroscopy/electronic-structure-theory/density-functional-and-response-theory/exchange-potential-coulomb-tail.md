# Asymptotic Coulomb Tail of the Exchange-Correlation Potential

For a finite atom or molecule, the exact Kohn-Sham exchange-correlation potential, normalized to vanish at infinity, decays like $-1/r$ at large distance, whatever the net charge; the exact-exchange potential has the same tail along directions where the highest occupied orbital dominates.

Consider $N$ electrons bound by nuclei of total charge $Z$ with $Z-N+1>0$, a nondegenerate $N$-electron ground state with density $n$, and first ionization energy $I=E_{N-1}-E_N>0$. Put $\kappa=\sqrt{2I}$ and $\beta=(Z-N+1)/\kappa-1$. Hypotheses: (H1) the density has the asymptotic form $n(\mathbf r)=a(\hat{\mathbf r})\,r^{2\beta}e^{-2\kappa r}\big(1+O(r^{-1})\big)$ as $r=|\mathbf r|\to\infty$, with $a>0$ smooth on the sphere, and the expansion may be differentiated twice term by term; (H2) $n$ is the ground-state density of a Kohn-Sham system $-\tfrac12\nabla^2+v_s$ with $v_s=v_{\mathrm{ext}}+v_H+v_{xc}$, where $v_{\mathrm{ext}}=-Z/r+O(r^{-2})$, $v_H$ the Hartree potential, and $v_{xc}(\mathbf r)\to0$ as $r\to\infty$; (H3) the highest occupied Kohn-Sham level $\varepsilon_H$ is nondegenerate, strictly above the other occupied levels, with real orbital $\phi_H$ nonvanishing outside a ball, so $n=\phi_H^2\big(1+O(e^{-cr})\big)$ for some $c>0$ together with two derivatives.

**Theorem.** (a) Under (H1)-(H3),

$$
v_{xc}(\mathbf r)=-\frac{1}{r}+O\!\left(\frac{1}{r^2}\right),\qquad v_s(\mathbf r)=-\frac{Z-N+1}{r}+O\!\left(\frac{1}{r^2}\right)\quad(r\to\infty),
$$

and $\varepsilon_H=-I$. In particular, for a neutral system $v_{xc}\sim-1/r$ and $v_s\sim-1/r$. (b) Let $v_x$ be the exact-exchange optimized effective potential, normalized to vanish at infinity, and fix a direction $\hat{\mathbf r}$ along which the exchange-only highest occupied orbital $\phi_H$ satisfies $\phi_j(r\hat{\mathbf r})/\phi_H(r\hat{\mathbf r})\to0$ exponentially for every other occupied orbital $\phi_j$ of the same spin. Then $v_x(r\hat{\mathbf r})=-1/r+o(1/r)$.

## Context

The $-1/r$ tail expresses the absence of self-interaction for an outgoing electron and controls Rydberg states, ionization energies and charge-transfer behavior. Semilocal approximations decay exponentially instead, which is a principal source of their failures for such properties.

## Depends on

None.

## Proof depends on

None.

## Expansion

Far out, the Kohn-Sham equation for $\phi_H$ gives $v_s-\varepsilon_H=\tfrac12\nabla^2\phi_H/\phi_H=\tfrac12\nabla^2\sqrt n/\sqrt n$ up to exponentially small terms. Writing $\ln\sqrt n=\beta\ln r-\kappa r+\tfrac12\ln a+O(r^{-1})$ and expanding the Laplacian in spherical coordinates gives $\tfrac12\nabla^2\sqrt n/\sqrt n=\tfrac12\kappa^2-\kappa(\beta+1)/r+O(r^{-2})$, angular derivatives contributing only at order $r^{-2}$. Since $v_s\to0$, the constant terms give $\varepsilon_H=-\kappa^2/2=-I$, and the $1/r$ terms give $v_s\sim-(Z-N+1)/r$; subtracting $v_{\mathrm{ext}}+v_H\sim-(Z-N)/r$ yields $v_{xc}\sim-1/r$. For (b), the exact-exchange potential far out reduces to the HOMO term $u_{x,H}$ plus the constant $\bar v_{x,H}-\bar u_{x,H}$, which vanishes by the normalization, and $u_{x,H}\sim-\int\phi_H^2(\mathbf r')|\mathbf r-\mathbf r'|^{-1}d\mathbf r'\sim-1/r$. Prerequisites include the rigorous many-body asymptotics behind (H1), asymptotic expansions of Laplacians in spherical coordinates, and the structure of the exchange OEP at large distance.

## Sources

- M. Levy, J. P. Perdew and V. Sahni, Exact differential equation for the density and ionization energy of a many-particle system, Phys. Rev. A 30 (1984) 2745-2748. [doi:10.1103/PhysRevA.30.2745](https://doi.org/10.1103/PhysRevA.30.2745)
- C.-O. Almbladh and U. von Barth, Exact results for the charge and spin densities, exchange-correlation potentials, and density-functional eigenvalues, Phys. Rev. B 31 (1985) 3231-3244. [doi:10.1103/PhysRevB.31.3231](https://doi.org/10.1103/PhysRevB.31.3231)
