# Transformed Eulerian mean: forced momentum and buoyancy budgets

Using residual velocities removes the eddy term from the buoyancy budget. The same covariance now contributes to vertical momentum transport.

Use Boussinesq quasi-geostrophy in $\beta$-plane geometry at small Rossby number. Take a constant Coriolis reference value $f_0\ne0$, constant reference density $\rho_0>0$ and a smooth profile $N(z)>0$ of buoyancy frequency. Use smooth real fields, periodic in the eastward coordinate $x$ with period $L>0$. Write $y$ for northward distance, $z$ for height and $t$ for time. Bars denote averages over $x$ and primes departures from them.

Write $(u,v)=(-\partial_y\psi,\partial_x\psi)$ for the geostrophic velocity from the periodic [streamfunction](quasi-geostrophic-potential-vorticity-equation.md) $\psi$, and $b$ for buoyancy relative to the stratified reference profile. The mean geostrophic velocity in the $y$ direction satisfies $\bar v=0$. Write $V,W$ for the mean ageostrophic velocities along $y,z$. Assume the Eulerian budgets with imposed mean acceleration $\bar X$ and buoyancy input $\bar Q$:

$$
\begin{aligned}
\partial_t\bar u-f_0 V&=-\partial_y\overline{u'v'}+\bar X,\\
\partial_t\bar b+N^2 W&=-\partial_y\overline{v'b'}+\bar Q,\\
\partial_y V+\partial_z W&=0.
\end{aligned}
$$

Use the [residual velocities associated with Eliassen–Palm transport](eliassen-palm-flux-and-non-acceleration-theorem.md). With $R=\overline{v'b'}/N^2$ set $V^*=V-\partial_zR$, $W^*=W+\partial_yR$. Include $\rho_0$ in the flux: $(F_y,F_z)=\rho_0(-\overline{u'v'},f_0 R)$.

Then the residual (TEM) equations are

$$
\begin{aligned}
\partial_t\bar u-f_0 V^*&=\rho_0^{-1}(\partial_yF_y+\partial_zF_z)+\bar X,\\
\partial_t\bar b+N^2 W^*&=\bar Q,\\
\partial_y V^*+\partial_z W^*&=0.
\end{aligned}
$$

## Depends on

- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](quasi-geostrophic-potential-vorticity-equation.md)
- [Eliassen–Palm flux and the Charney–Drazin non-acceleration theorem](eliassen-palm-flux-and-non-acceleration-theorem.md)

## Proof depends on

None.

## Sources

- P. H. Haynes, [*Fluid Dynamics of Climate (PHH part)*](https://www.damtp.cam.ac.uk/user/phh1/atmosocean/notes2020-21_lectures11-15_19-24.pdf), Cambridge Part III, 27 November 2020, §8.1, p. 2, (8.3), §13.1, p. 21, and §§13.3–13.4, pp. 23–25, (13.8)–(13.17), for the periodic average, the vanishing geostrophic mean in $y$ (p. 24, before (13.8)) and the Cartesian transformation without imposed inputs. Expressing density in buoyancy units gives $R$ above.
- P. Haynes, [*Stratospheric Dynamics*](https://www.damtp.cam.ac.uk/user/phh1/papers/annrev.pdf), Annu. Rev. Fluid Mech. 37 (2005), §3.1, pp. 274–275, (3.1)–(3.4), for mechanical and thermal sources in the TEM budgets. That model uses log-pressure height and latitude, with linear drag and radiative heating. Here $\bar X,\bar Q$ denote the corresponding net inputs in acceleration and buoyancy-rate units, without prescribing a closure.
- L. Boljka and T. Birner, [*Tropopause-level planetary wave source and its role in two-way troposphere–stratosphere coupling*](https://wcd.copernicus.org/articles/1/555/2020/wcd-1-555-2020.pdf), Weather Clim. Dynam. 1 (2020), §2, pp. 556–557, (2)–(3), for the separate mechanical source alongside the wave force in pressure coordinates.
