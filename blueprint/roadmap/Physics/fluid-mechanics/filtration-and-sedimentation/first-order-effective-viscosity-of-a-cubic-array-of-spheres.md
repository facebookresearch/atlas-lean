# First-order effective viscosity of a cubic array of spheres

For neutrally buoyant rigid spheres of radius $a$ centred on the integer lattice inside a ball and driven by a linear boundary flow, the effective viscosity defined by viscous dissipation satisfies $|\hat\eta-\eta(1+\tfrac52\phi)|\le C\eta\phi^{3/2}$ with $\phi=\tfrac43\pi a^3$, and a constant $C$ independent of $a$ and of the number of spheres.

Let $\eta>0$, let $\epsilon\ne0$ be a real symmetric traceless $3\times3$ matrix, let $R>1$ and $0<a<\tfrac12$, and put $\phi=\tfrac43\pi a^3$ (so $0<\phi<\pi/6$). Let $\Omega=B(0,R)$, let $x^1,\dots,x^N$ be the points of $\mathbb Z^3\cap B(0,R-1)$, let $B^l$ be the closed ball of radius $a$ about $x^l$, and let $\Omega_F=\Omega\setminus\bigcup_lB^l$. Let $(u,p)$, smooth on the closure of $\Omega_F$, solve

$$\eta\,\Delta u=\nabla p,\qquad\nabla\cdot u=0\quad\text{in }\Omega_F,$$

with $u=v^l+\omega^l\times(x-x^l)$ on $\partial B^l$ for some $v^l,\omega^l\in\mathbb R^3$, $u=\epsilon x$ on $\partial\Omega$, and zero force and torque on every sphere, $\int_{\partial B^l}\sigma n\,dS=0$ and $\int_{\partial B^l}\sigma n\times(x-x^l)\,dS=0$, where $\sigma=-pI+2\eta e$ and $e=\tfrac12(\nabla u+\nabla u^{\mathsf T})$. Define the dissipation rate and the effective viscosity

$$\mathcal E(u)=2\eta\int_{\Omega_F}e:e\,dx,\qquad \hat\eta=\frac{\mathcal E(u)}{2\,|\Omega|\,\epsilon:\epsilon},$$

so that $\hat\eta$ is the uniform viscosity with which the linear flow $\epsilon x$ would dissipate as much energy in $\Omega$. Then there is a constant $C>0$, independent of $a$ and of the number $N$ of spheres, with

$$\Big|\hat\eta-\eta\Big(1+\frac52\phi\Big)\Big|\le C\,\eta\,\phi^{3/2}.$$

Here $\phi$ is the volume fraction of one unit lattice cell, so the ratio of the spheres' volume to that of $\Omega$ differs from it by a boundary layer.

## Depends on

None.

## Proof depends on

- [Effective viscosity of a dilute suspension of rigid spheres](effective-viscosity-of-a-dilute-suspension-of-spheres.md)

## Expansion

The proof has two bounds. The lower bound $\eta(1+\tfrac52\phi)\le\hat\eta+C\eta\phi^{5/3}$ comes from an energy argument with the dilute trial field that superposes one single-sphere solution per sphere, the field of the linked page. The upper bound compares $u$ with the solution $u^+$ whose spheres move with the imposed flow, $u^+=\epsilon x^l$ on $\partial B^l$. It then estimates the tractions on the fluid boundary in terms of the boundary velocity through a boundary-integral formulation of the Stokes system, with explicit constants. A full set of pages needs:

- existence, uniqueness and smoothness for the Stokes system with force-free and torque-free rigid inclusions in a bounded domain;
- the minimum-dissipation characterization of that solution, which turns trial fields into bounds on $\mathcal E(u)$;
- the single-layer and double-layer potentials of the Stokes system and the estimate $\|\sigma n\|_{H^{\alpha-1}(\Gamma)}\le C\|u\|_{H^{\alpha}(\Gamma)}$ for Dirichlet data with zero flux, $\alpha\ge\tfrac12$;
- the explicit traction, pressure and normal-derivative bounds on the spheres that make the constants uniform in $a$ and $N$.

Gérard-Varet and Höfer, and Duerinckx and Gloria, prove the first-order law under much weaker conditions on the positions of the spheres; each is a separate statement.

## Sources

- B. M. Haines and A. L. Mazzucato, A proof of Einstein's effective viscosity for a dilute suspension of spheres, *SIAM Journal on Mathematical Analysis* 44 (2012) 2120–2145, [doi:10.1137/100810319](https://doi.org/10.1137/100810319). The statement above follows the open version [arXiv:1104.1102v1](https://arxiv.org/abs/1104.1102v1): the setting and the definition of the effective viscosity in Section 1.1, eqs. (1.4)–(1.6), and Theorem 3.1.
- D. Gérard-Varet and R. M. Höfer, Mild assumptions for the derivation of Einstein's effective viscosity formula, *Communications in Partial Differential Equations* 46 (2021) 611–629, [doi:10.1080/03605302.2020.1850780](https://doi.org/10.1080/03605302.2020.1850780); open version [arXiv:2002.04846v3](https://arxiv.org/abs/2002.04846v3).
- M. Duerinckx and A. Gloria, *On Einstein's Effective Viscosity Formula*, Memoirs of the European Mathematical Society, EMS Press (2023), [doi:10.4171/MEMS/7](https://doi.org/10.4171/MEMS/7); open version [arXiv:2008.03837v3](https://arxiv.org/abs/2008.03837v3).
