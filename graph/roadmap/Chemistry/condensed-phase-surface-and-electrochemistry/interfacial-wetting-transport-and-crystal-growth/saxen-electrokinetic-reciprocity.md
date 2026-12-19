# Saxén Electrokinetic Reciprocity and Dukhin Surface-Conduction Correction

Onsager symmetry of the linear flow–current coefficients of a charged capillary implies Saxén's relation between streaming potential and electro-osmotic flow; for thin double layers, surface conduction lowers the streaming potential by the factor $1/(1+2\mathrm{Du})$.

Let a charged capillary or porous plug separate two reservoirs with pressure difference $\Delta p$ and electric potential difference $\Delta\phi$ (each defined as downstream minus upstream). In the linear regime the volume flow $J$ and electric current $I$ are

$$
J=L_{11}(-\Delta p)+L_{12}(-\Delta\phi),\qquad I=L_{21}(-\Delta p)+L_{22}(-\Delta\phi),
$$

with $L_{11}>0$, $L_{22}>0$ and positive semidefinite symmetric part. (i) If Onsager reciprocity $L_{12}=L_{21}$ holds, then Saxén's relation holds:

$$
\left(\frac{\Delta\phi}{\Delta p}\right)_{I=0}=-\frac{L_{21}}{L_{22}}=-\left(\frac{J}{I}\right)_{\Delta p=0}.
$$

(ii) For a straight cylindrical capillary of radius $a$ and length $L$ with uniform zeta potential $\zeta$, fluid permittivity $\varepsilon$ and viscosity $\eta$, bulk conductivity $\sigma_b>0$ and surface conductivity $K^\sigma\ge0$, in the thin-double-layer limit $\kappa a\to\infty$ the Stokes and Poisson–Boltzmann equations give, with $A=\pi a^2$,

$$
L_{11}=\frac{\pi a^4}{8\eta L},\qquad L_{12}=L_{21}=-\frac{\varepsilon\zeta}{\eta}\frac{A}{L},\qquad L_{22}=\sigma_b\frac{A}{L}\,(1+2\,\mathrm{Du}),\qquad \mathrm{Du}=\frac{K^\sigma}{\sigma_ba},
$$

so reciprocity holds and the streaming potential is

$$
\left(\frac{\Delta\phi}{\Delta p}\right)_{I=0}=\frac{\varepsilon\zeta}{\eta\,\sigma_b}\cdot\frac{1}{1+2\,\mathrm{Du}},
$$

that is, the Helmholtz–Smoluchowski value reduced by the factor $1/(1+2\mathrm{Du})$.

## Context

Saxén's relation lets either electrokinetic experiment, streaming potential or electro-osmosis, determine the same coupling coefficient and hence the zeta potential, and the Dukhin correction is essential for interpreting data on highly charged surfaces and fine pores.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i) is linear algebra: setting $I=0$ gives $-\Delta\phi=-(L_{21}/L_{22})(-\Delta p)$, setting $\Delta p=0$ gives $J/I=L_{12}/L_{22}$, and reciprocity identifies the two. For (ii), the axial Stokes equation with electric body force $-\rho_eE$ and the Poisson equation $\varepsilon\nabla^2\psi=-\rho_e$ integrate twice to give the electro-osmotic plug velocity $-\varepsilon\zeta E/\eta$ outside the double layer, which yields $L_{12}$; the streaming current carried by the advected double-layer charge, integrated by parts with the same Poisson equation, yields the same expression for $L_{21}$, verifying reciprocity directly. The conductance adds the bulk contribution $\sigma_bA/L$ and the surface contribution $2\pi aK^\sigma/L$, which gives the factor $1+2\mathrm{Du}$. Prerequisites are the thin-double-layer asymptotics of the Poisson–Boltzmann–Stokes problem, the Onsager reciprocity theorem from microscopic reversibility, and the definition of surface conductivity as an excess conductance.

## Sources

- [P. Mazur, J. Th. G. Overbeek, On electro-osmosis and streaming-potentials in diaphragms, Recl. Trav. Chim. Pays-Bas 70 (1951) 83–91](https://doi.org/10.1002/recl.19510700112)
