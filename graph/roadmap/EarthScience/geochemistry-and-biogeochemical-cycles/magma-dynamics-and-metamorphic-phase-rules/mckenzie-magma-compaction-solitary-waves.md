# McKenzie Compaction Length and Magma Solitary Waves

In McKenzie's two-phase theory of melt migration, the compaction length sets the length scale for the dispersion relation and solitary-wave profiles below.

Let melt of viscosity $\mu$ percolate through a matrix with shear viscosity $\eta$ and bulk viscosity $\zeta$. The permeability is $k_{\phi}=k_0(\phi/\phi_0)^n$ with real exponent $n>1$, where $k_0$ is the permeability at the background porosity $\phi_0\ll1$. Let $\Delta\rho$ be the melt–matrix density contrast and $g$ the gravitational acceleration. McKenzie (1984) defines the compaction length and the percolation speed as

$$\delta_c=\sqrt{\frac{k_0\left(\zeta+\frac{4}{3}\eta\right)}{\mu}},\qquad w_0=\frac{k_0\Delta\rho\,g}{\mu\phi_0}.$$

Scale porosity by $\phi_0$, the vertical coordinate $z$ (pointing upward) by $\delta_c$, and time by $\delta_c/w_0$. Take matrix viscosities independent of porosity. Scott and Stevenson (1984) state that, in the small-porosity limit, the one-dimensional porosity $\phi(z,t)>0$ then obeys

$$\partial_t\phi+\partial_z\left(\phi^n\right)-\partial_z\left(\phi^n\,\partial_z\partial_t\phi\right)=0.$$

For any real exponent $n>1$ and scaled peak porosity $A>1$, the theorem has three parts.

1. **Dispersion.** For all real wave numbers $\kappa$ and frequencies $\omega$, the mode $\psi(z,t)=\cos(\kappa z-\omega t)$ satisfies the linearized equation

    $$\partial_t\psi+n\,\partial_z\psi-\partial_z^2\partial_t\psi=0$$

    at every $(z,t)\in\mathbb{R}^2$ if and only if

    $$\omega=\frac{n\kappa}{1+\kappa^2}.$$

2. **Solitary waves.** There is exactly one real speed $c>n$ that satisfies

    $$\int_1^A\frac{c(s-1)-(s^n-1)}{s^n}\,ds=0$$

    and admits exactly one profile $f:\mathbb{R}\to\mathbb{R}$ with all the following properties, including item 3. In the traveling coordinate $\xi=z-ct$, the profile is even and of class $C^2$, with $f(0)=A$ and $1<f(\xi)\leq A$ for every real $\xi$. There are constants $\alpha,C>0$ such that $|f(\xi)-1|\leq C e^{-\alpha|\xi|}$ for every $\xi$. The profile satisfies the first integral

    $$\frac{1}{2}\left(f'(\xi)\right)^2=\int_1^{f(\xi)}\frac{c(s-1)-(s^n-1)}{c\,s^n}\,ds\qquad(\xi\in\mathbb{R}).$$

3. **Explicit case $n=3$.** If $n=3$, then $c=2A+1$ and for every $\xi$ with $1<f(\xi)<A$ the value $y=f(\xi)$ satisfies

    $$|\xi|=\sqrt{A+\tfrac{1}{2}}\left[2\sqrt{A-y}+\frac{1}{\sqrt{A-1}}\ln\frac{\sqrt{A-1}+\sqrt{A-y}}{\sqrt{A-1}-\sqrt{A-y}}\right].$$

## Sources

- D. McKenzie, The generation and compaction of partially molten rock, *Journal of Petrology* 25 (1984), no. 3, pp. 713-765, [DOI:10.1093/petrology/25.3.713](https://doi.org/10.1093/petrology/25.3.713), at the sections that derive the equations of melt percolation through a compacting matrix and define the compaction length, for the compaction length and the percolation speed in the preamble (not read; unverified).
- D. R. Scott and D. J. Stevenson, Magma solitons, *Geophysical Research Letters* 11 (1984), no. 11, pp. 1161-1164, [DOI:10.1029/gl011i011p01161](https://doi.org/10.1029/gl011i011p01161), at the derivation of the dimensionless one-dimensional magma equation and of its solitary-wave solutions, including the closed form for $n=3$, for the magma equation and items 2 and 3 (not read; unverified).
- V. Barcilon and F. M. Richter, Nonlinear waves in compacting media, *Journal of Fluid Mechanics* 164 (1986), pp. 429-448, [DOI:10.1017/s0022112086002628](https://doi.org/10.1017/s0022112086002628), at the linear dispersion analysis of the magma equation and the construction of its solitary waves for general $n$, for items 1 and 2 (not read; unverified).
