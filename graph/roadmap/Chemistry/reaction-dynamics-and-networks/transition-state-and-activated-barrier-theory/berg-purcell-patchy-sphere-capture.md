# Berg–Purcell Diffusive Capture Rate for a Patchy Sphere

A reflecting sphere of radius $R$ carrying $N$ small, well-separated absorbing disks of radius $s$ captures diffusing molecules at the rate $J=4\pi DRc_\infty\,\frac{Ns}{Ns+\pi R}$ in the Berg–Purcell approximation, so half the perfect-absorber rate needs only $N=\pi R/s$ patches.

Let $D>0$ be a diffusion coefficient, $c_\infty>0$ a far-field concentration, $B_R\subset\mathbb{R}^3$ a ball of radius $R>0$, and $A_1,\dots,A_N\subset\partial B_R$ pairwise disjoint geodesic disks of radius $s$ with $0 < s < R$. The steady concentration $c$ is the solution of

$$
\Delta c=0\ \text{in}\ \mathbb{R}^3\setminus\overline{B_R},\qquad c=0\ \text{on}\ \textstyle\bigcup_iA_i,\qquad \partial_nc=0\ \text{on}\ \partial B_R\setminus\textstyle\bigcup_iA_i,\qquad c(x)\to c_\infty\ (|x|\to\infty),
$$

and the capture rate is the total diffusive flux $J=D\int_{\partial B_R}\partial_nc\,dA$, where $\partial_n$ is the derivative along the unit normal pointing out of $B_R$ into the exterior domain, so that $J>0$.

Theorem.

1. (Rigorous bounds.) $0 < J\le 4\pi DRc_\infty$, with $J$ nondecreasing when patches are added or enlarged, and $4\pi DRc_\infty$ the flux to the fully absorbing sphere.
2. (Berg–Purcell formula.) Modelling the sphere's access resistance $1/(4\pi DR)$ in series with the $N$ patch access resistances $1/(4Ds)$ in parallel (the resistance of one absorbing disk on an otherwise reflecting plane) gives

$$
J_{\mathrm{BP}}=\frac{c_\infty}{\frac{1}{4\pi DR}+\frac{1}{4DsN}}=4\pi DRc_\infty\,\frac{Ns}{Ns+\pi R},
$$

which is the leading-order approximation to $J$ when $s/R\to 0$, the patches are separated by distances large compared with $s$, and the covered area fraction $Ns^2/(4R^2)$ is small.
3. (Consequences of the formula.) $J_{\mathrm{BP}}\simeq 4DsNc_\infty$ (independent patches) when $Ns\ll\pi R$, $J_{\mathrm{BP}}\to 4\pi DRc_\infty$ when $Ns\gg\pi R$, and $J_{\mathrm{BP}}=2\pi DRc_\infty$ exactly when $N=\pi R/s$, at which point the patches cover the area fraction $\pi s/(4R)$, of order $s/R$.

## Context

Berg and Purcell showed that a cell needs only a sparse covering of receptors to capture ligands almost as efficiently as a fully absorbing surface, a principle that recurs in chemoreception, heterogeneous catalysis on partially active surfaces and diffusion-limited enzyme kinetics.

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1 follows from the maximum principle and the Dirichlet variational characterization of the flux as a capacity-type minimum of $D\int|\nabla u|^2$ over functions equal to $c_\infty$ at infinity and vanishing on the absorbing set, which is monotone in that set and is attained by the fully absorbing sphere when the absorbing set is all of $\partial B_R$. Item 2 uses the electrostatic analogy: a single disk of radius $s$ on a reflecting plane has flux $4Dsc_{\mathrm{loc}}$ from the Weber solution, independent patches add in parallel, and matching the patch fluxes to the far field of a uniformly absorbing sphere gives the series resistance; rigorous justification of the leading order is a matched-asymptotics or homogenization result for the mixed boundary-value problem. Item 3 is algebra. Prerequisites are the exterior Dirichlet and Neumann mixed problem for the Laplacian with its variational principle, the Weber solution for the disk, and asymptotic analysis of small absorbing patches.

## Sources

- H. C. Berg and E. M. Purcell, Physics of chemoreception, Biophys. J. 20 (1977) 193–219. [doi:10.1016/s0006-3495(77)85544-6](https://doi.org/10.1016/s0006-3495%2877%2985544-6)
