# Upper-ocean mixed-layer heat budget

We define the bulk mixed-layer heat budget: a well-mixed upper-ocean layer of depth $h$ and temperature $T_m$ warms or cools through the net surface heat flux, horizontal advection by the layer velocity, and entrainment of colder water from below when the layer deepens relative to the fluid.

Let $z$ be height, positive upward, with $z = 0$ a fixed mean sea surface, and let the mixed-layer base be $z = -h(x, y, t)$ with $h > 0$. Let $T_m$ and $\mathbf{u}_m$ be the temperature and horizontal velocity, taken uniform over the layer, $T_d$ the temperature just below its base, $\rho_0 > 0$ a reference density and $c_p > 0$ the specific heat of seawater. Let $Q_{\mathrm{net}}$ (in $\mathrm{W\,m^{-2}}$, positive into the ocean) be the sum of the net shortwave, longwave, sensible and latent surface fluxes minus the shortwave flux penetrating below $z = -h$. Define the entrainment velocity and the Heaviside function

$$
w_e = \frac{\partial h}{\partial t} + \mathbf{u}_m\cdot\nabla h + w(-h), \qquad \mathcal{H}(s) = \begin{cases}1, & s > 0,\\ 0, & s \le 0,\end{cases}
$$

with $w(-h)$ the vertical velocity at the base, so that $w_e$ is the signed speed at which fluid crosses the base into the mixed layer, relative to the base. The bulk heat budget is defined as

$$
\rho_0c_ph\left(\frac{\partial T_m}{\partial t} + \mathbf{u}_m\cdot\nabla T_m\right) = Q_{\mathrm{net}} - \rho_0c_p\,\mathcal{H}(w_e)\,w_e\,(T_m - T_d).
$$

The model neglects turbulent diffusion across the base other than entrainment, horizontal diffusion and eddy correlations within the layer. Entrainment acts only while $w_e > 0$ and cools the layer when $T_d < T_m$; detrainment ($w_e \le 0$) contributes no direct temperature tendency, while surface flux and advection still act. For a purely surface-forced layer, $\partial T_m/\partial t = Q_{\mathrm{net}}/(\rho_0c_ph)$: with $Q_{\mathrm{net}} = 100\ \mathrm{W\,m^{-2}}$, $h = 50\ \mathrm{m}$, $\rho_0 = 1025\ \mathrm{kg\,m^{-3}}$ and $c_p = 3990\ \mathrm{J\,kg^{-1}\,K^{-1}}$ this is about $0.042\ \mathrm{K}$ per day.

## Depends on

- [Vertically integrated Ekman transport](../../ekman-transport-and-ekman-pumping/ekman-transport.md)

## Proof depends on

None.

## Sources

- E. B. Kraus and J. S. Turner, A one-dimensional model of the seasonal thermocline II. The general theory and its consequences, Tellus 19 (1967), 98–106, [DOI:10.3402/tellusa.v19i1.9753](https://doi.org/10.3402/tellusa.v19i1.9753)
- L. D. Talley, G. L. Pickard, W. J. Emery, and J. H. Swift, Descriptive Physical Oceanography, 6th ed., Academic Press (2011), Section 7.4, [DOI:10.1016/C2009-0-24322-4](https://doi.org/10.1016/C2009-0-24322-4)
