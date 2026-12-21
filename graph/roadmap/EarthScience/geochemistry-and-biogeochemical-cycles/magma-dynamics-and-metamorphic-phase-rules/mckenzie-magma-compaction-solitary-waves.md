# McKenzie Compaction Length and Magma Solitary Waves

McKenzie (1984) and Scott and Stevenson (1984) state that, in McKenzie's two-phase theory of melt migration, the compaction length sets the scale of dispersion, and that the one-dimensional magma equation has a one-parameter family of solitary porosity waves whose speed increases with amplitude.

Let melt of viscosity $\mu$ percolate through a matrix with shear viscosity $\eta$ and bulk viscosity $\zeta$. The permeability is $k_{\phi}=k_0(\phi/\phi_0)^n$ with exponent $n>1$, and the background porosity is $\phi_0\ll1$. Let $\Delta\rho$ be the melt–matrix density contrast. McKenzie (1984) defines the compaction length and the percolation speed as

$$\delta_c=\sqrt{\frac{k_0\left(\zeta+\frac{4}{3}\eta\right)}{\mu}},\qquad w_0=\frac{k_0\Delta\rho\,g}{\mu\phi_0}.$$

Scale porosity by $\phi_0$, the vertical coordinate $z$ (pointing upward) by $\delta_c$, and time by $\delta_c/w_0$. Take matrix viscosities independent of porosity. Scott and Stevenson (1984) state that, in the small-porosity limit, the one-dimensional porosity $\phi(z,t)>0$ then obeys

$$\partial_t\phi+\partial_z\left(\phi^n\right)-\partial_z\left(\phi^n\,\partial_z\partial_t\phi\right)=0.$$

The theorem has three parts.

1. **Dispersion.** Barcilon and Richter (1986) state that small perturbations $\phi=1+\epsilon e^{i(\kappa z-\omega t)}$ obey, to first order in $\epsilon$,

    $$\omega=\frac{n\kappa}{1+\kappa^2}.$$

2. **Solitary waves.** Scott and Stevenson (1984) and Barcilon and Richter (1986) state that for every amplitude $A>1$ there is a unique speed $c>n$ such that

    $$\int_1^A\frac{c(s-1)-(s^n-1)}{s^n}\,ds=0,$$

    and a traveling wave $\phi=f(z-ct)$ that is unique up to translation, even about its maximum $f=A$, and satisfies $1<f\leq{A}$ and $f\to1$ exponentially as $|z-ct|\to\infty$, and that, with $\xi=z-ct$, the profile satisfies

    $$\frac{1}{2}\left(f'\right)^2=\int_1^f\frac{c(s-1)-(s^n-1)}{c\,s^n}\,ds.$$

3. **Explicit case $n=3$.** Scott and Stevenson (1984) state that the speed is $c=2A+1$ and that, with the peak at $\xi=0$, the profile is given implicitly for $1<f\leq{A}$ by

    $$|\xi|=\sqrt{A+\tfrac{1}{2}}\left[2\sqrt{A-f}+\frac{1}{\sqrt{A-1}}\ln\frac{\sqrt{A-1}+\sqrt{A-f}}{\sqrt{A-1}-\sqrt{A-f}}\right].$$

## Depends on

- [Darcy law with intrinsic permeability and hydraulic head](../../../Physics/fluid-mechanics/porous-media/flow-in-porous-media/darcy-law-with-intrinsic-permeability-and-hydraulic-head.md)

## Proof depends on

- [Darcy law with intrinsic permeability and hydraulic head](../../../Physics/fluid-mechanics/porous-media/flow-in-porous-media/darcy-law-with-intrinsic-permeability-and-hydraulic-head.md)

## Sources

- D. McKenzie, The generation and compaction of partially molten rock, *Journal of Petrology* 25 (1984), no. 3, pp. 713-765, [DOI:10.1093/petrology/25.3.713](https://doi.org/10.1093/petrology/25.3.713), at the sections that derive the equations of melt percolation through a compacting matrix and define the compaction length, for the compaction length and the percolation speed in the preamble (not read; unverified).
- D. R. Scott and D. J. Stevenson, Magma solitons, *Geophysical Research Letters* 11 (1984), no. 11, pp. 1161-1164, [DOI:10.1029/gl011i011p01161](https://doi.org/10.1029/gl011i011p01161), at the derivation of the dimensionless one-dimensional magma equation and of its solitary-wave solutions, including the closed form for $n=3$, for the magma equation and items 2 and 3 (not read; unverified).
- V. Barcilon and F. M. Richter, Nonlinear waves in compacting media, *Journal of Fluid Mechanics* 164 (1986), pp. 429-448, [DOI:10.1017/s0022112086002628](https://doi.org/10.1017/s0022112086002628), at the linear dispersion analysis of the magma equation and the construction of its solitary waves for general $n$, for items 1 and 2 (not read; unverified).
