# Flory–Huggins mixing free energy of a swollen network

**Definition.** Fix solvent molecular volume $v > 0$, absolute temperature $T > 0$, Boltzmann's constant $k > 0$, and dimensionless Flory–Huggins interaction parameter $\chi \in \mathbb{R}$. The mixing free energy per unit dry polymer volume is a function $W_m:\mathbb{R}\to\mathbb{R}$ subject to the following conditions for every solvent concentration $C > 0$ (number of solvent molecules per unit dry polymer volume). Its values at $C\le 0$ are unrestricted.

Under molecular incompressibility, the volume swelling ratio $J$ and polymer volume fraction $\phi$ satisfy

$$
J = 1 + v C > 1, \qquad \phi = \frac{1}{J} = \frac{1}{1 + v C} \in (0, 1).
$$

The two expressions for the energy are

$$
\begin{aligned}
W_m(C) &= -\frac{k T}{v}\left[v C \ln\left(1 + \frac{1}{v C}\right) + \frac{\chi}{1 + v C}\right] \\
&= \frac{k T}{v}\left[(J-1)\ln(1-J^{-1}) + \chi(1-J^{-1})\right] - \frac{\chi k T}{v}.
\end{aligned}
$$

With $v,T,k,\chi$ fixed, $W_m$ is differentiable at $C$. Its derivative is the mixing contribution to the solvent chemical potential:

$$
\frac{\partial W_m}{\partial C} = k T\left[\ln\frac{v C}{1 + v C} + \frac{1}{1 + v C} + \frac{\chi}{(1 + v C)^2}\right] = k T\big[\ln(1 - \phi) + \phi + \chi \phi^2\big].
$$

## Sources

- S. Kolle, O. Ahanotu, A. Meeks et al., "On the mechanism of marine fouling-prevention performance of oil-containing silicone elastomers", *Scientific Reports* 12 (2022), 11799, <https://doi.org/10.1038/s41598-022-15553-4> (PMC9276722): Results, subsection "Applying Flory–Rehner theory to PDMS gel swelling" (molecular incompressibility $J = 1 + v C$, mixing free energy $W_{\mathrm{mix}}(J)$, and chemical-potential derivative $J^{-1} + \ln(1 - J^{-1}) + \chi J^{-2}$) (not read; unverified).
- W. Hong, X. Zhao, J. Zhou and Z. Suo, "A theory of coupled diffusion and large deformation in polymeric gels", *Journal of the Mechanics and Physics of Solids* 56(5) (2008), 1779–1793, <https://doi.org/10.1016/j.jmps.2007.11.010>: Section 3, Eqs. (16), (20), (22), and (24) (molecular incompressibility, $W_m(C)$, and $\partial W_m / \partial C$) (not read; unverified).
