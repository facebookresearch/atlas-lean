# Rossby wave activity with a potential-vorticity source

The local budget for a linear Rossby wave includes production or loss of activity by nonconservative changes in potential vorticity.

Use the Boussinesq $\beta$-plane model with Coriolis reference value $f_0\ne0$, northward gradient $\beta\in\mathbb R$, constant density scale $\rho_0>0$ and smooth stratification $N(z)>0$ (buoyancy frequency). Work in the interior, with $x$ eastward and periodic of period $L>0$, $y$ northward, $z$ upward and $t$ time. All fields are smooth and real. A bar averages over one period in $x$; a prime subtracts that average.

Let $q$ denote [potential vorticity in quasi-geostrophy](quasi-geostrophic-potential-vorticity-equation.md) computed from $\psi=\bar\psi+\psi'$. Take $\bar\psi(y,z)$ steady, with zonal wind $U=-\partial_y\bar\psi$ and $G=\partial_y\bar q\ne0$. Suppose a small disturbance $\psi'$ obeys the linearized equation with nonconservative tendency $S'$:

$$
(\partial_t+U\partial_x)q'+Gv'=S',
\qquad (u',v',b')=(-\partial_y\psi',\partial_x\psi',f_0\partial_z\psi').
$$

Use density-weighted [Eliassen–Palm transport](eliassen-palm-flux-and-non-acceleration-theorem.md). The flux components along $y,z$ and the activity per unit volume are

$$
(F_y,F_z)=\rho_0\left(-\overline{u'v'},\frac{f_0}{N^2}\overline{v'b'}\right),
\qquad A=\frac{\rho_0}{2G}\overline{(q')^2}.
$$

Then the activity budget in this linear model is

$$
\partial_t A+\partial_y F_y+\partial_z F_z=D,
\qquad D=\frac{\rho_0}{G}\overline{S'q'}.
$$

## Depends on

- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](quasi-geostrophic-potential-vorticity-equation.md)
- [Eliassen–Palm flux and the Charney–Drazin non-acceleration theorem](eliassen-palm-flux-and-non-acceleration-theorem.md)

## Proof depends on

- [Eliassen–Palm flux and the Charney–Drazin non-acceleration theorem](eliassen-palm-flux-and-non-acceleration-theorem.md): Taylor–Bretherton identity, here $\rho_0\overline{v'q'}=\partial_y F_y+\partial_z F_z$.

## Sources

- T. Birner, D. W. J. Thompson and T. G. Shepherd, [*Up-gradient eddy fluxes of potential vorticity near the subtropical jet*](https://centaur.reading.ac.uk/35573/1/Birner2013GRL.pdf), Geophys. Res. Lett. 40 (2013), §2, pp. 5988–5989, paragraphs 6–9, especially (1) on p. 5989. Their Cartesian variance budget gives the quadratic production $\overline{S'q'}$ and transport term $-G\overline{v'q'}$. Use its quadratic part for linear disturbances, scaled by $\rho_0/G$ with $G$ fixed in time. Their higher-order nonlinear transport is not part of this model.
- P. H. Haynes, [*Fluid Dynamics of Climate (PHH part)*](https://www.damtp.cam.ac.uk/user/phh1/atmosocean/notes2020-21_lectures11-15_19-24.pdf), Cambridge Part III, 27 November 2020, §10.1, p. 13, (10.1), and §§13.1–13.2, pp. 21–22, (13.1)–(13.2). Here the mean is frozen in time, $S'$ denotes his $D'$, and buoyancy replaces density fluctuations. The whole balance is scaled by $\rho_0$.
- L. Boljka and T. Birner, [*Tropopause-level planetary wave source and its role in two-way troposphere–stratosphere coupling*](https://wcd.copernicus.org/articles/1/555/2020/wcd-1-555-2020.pdf), Weather Clim. Dynam. 1 (2020), §2, pp. 556–557, (1)–(3), for the sourced activity budget and the eddy flux of $q$. They use pressure and latitude and leave $D$ unspecified.
