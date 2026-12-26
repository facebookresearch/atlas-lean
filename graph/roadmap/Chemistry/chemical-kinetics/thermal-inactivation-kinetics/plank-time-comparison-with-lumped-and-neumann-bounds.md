# Comparison of Plank's freezing time with the lumped latent-energy and one-phase Neumann bounds

Plank's quasistatic freezing time bridges two limits: its convective term recovers the lumped latent-energy lower bound of
[Minimum freezing time from a latent-energy account](minimum-freezing-time-from-a-latent-energy-account.md), while in the isothermal-wall slab
limit it strictly underestimates the exact one-phase Neumann freezing time yet matches it asymptotically as the Stefan number tends to zero.

**Theorem (Bounds bracketing Plank's freezing time).** Fix $d \in \{1, 2, 3\}$ and characteristic full size $a = 2 r_0 > 0$ (symmetric
infinite slab of thickness $a$, infinite circular cylinder of diameter $a$, or sphere of diameter $a$), frozen density $\rho_f > 0$, frozen
thermal conductivity $k_f > 0$, frozen specific heat $c_s > 0$, frozen thermal diffusivity $\alpha_s := k_f/(\rho_f c_s) > 0$, latent heat of
fusion per unit mass $\lambda > 0$, surface convective coefficient $h > 0$, freezing temperature $T_f$, and ambient temperature $T_a < T_f$.
Write $\mathrm{Bi} := h r_0 / k_f = h a / (2 k_f) > 0$ for the Biot number, $\mathrm{St} := c_s (T_f - T_a)/\lambda > 0$ for the solid
Stefan number, and

$$
t_{\mathrm{Plank}} := \frac{\rho_f \lambda}{T_f - T_a}\left(\frac{a}{2 d h} + \frac{a^2}{8 d k_f}\right)
$$

for [Plank's quasistatic freezing-time formula for symmetric bodies](planks-quasistatic-freezing-time-formula.md). Then:

1. **Comparison with the lumped latent-energy lower bound.** Take a representative finite region of volume $V > 0$ and cooled outer surface
   area $A_{\mathrm{surf}} > 0$ ($V = A a, A_{\mathrm{surf}} = 2A$ for a slab section of face area $A > 0$; $V = \pi r_0^2 L$,
   $A_{\mathrm{surf}} = 2\pi r_0 L$ for a cylinder segment of length $L > 0$; $V = \frac{4}{3}\pi r_0^3, A_{\mathrm{surf}} = 4\pi r_0^2$
   for a sphere), so sample mass is $m = \rho_f V$ and the latent-only cooling load for $T_0 = T_{\mathrm{end}} = T_f$ in
   [Minimum freezing time from a latent-energy account](minimum-freezing-time-from-a-latent-energy-account.md) is $Q = \rho_f V \lambda$.
   If the outer surface temperature remains in $[T_a, T_f]$, Newton cooling $P(t) = h A_{\mathrm{surf}}(T_{\mathrm{surf}}(t) - T_a)$ satisfies
   $0 \le P(t) \le P_{\max} := h A_{\mathrm{surf}}(T_f - T_a)$, yielding the lumped lower bound
   $t_{\min} := Q / P_{\max} = \frac{\rho_f \lambda}{T_f - T_a}\frac{a}{2 d h}$. Across all three geometries ($d \in \{1, 2, 3\}$),

    $$
    t_{\mathrm{Plank}} = t_{\min}\left(1 + \frac{\mathrm{Bi}}{2}\right) > t_{\min}, \qquad \lim_{\mathrm{Bi} \to 0^+} \frac{t_{\mathrm{Plank}}}{t_{\min}} = 1.
    $$

2. **Comparison with the exact one-phase Neumann freezing time.** For the slab ($d = 1$) in the Dirichlet limit $h \to \infty$ ($T(0, t) = T_a$
   on $x > 0$ initially liquid at $T_f$), let $t_{\mathrm{Plank},\infty} := \frac{\rho_f \lambda a^2}{8 k_f (T_f - T_a)} = \frac{r_0^2}{2\alpha_s\mathrm{St}}$
   and let $t_{\mathrm{Neumann}}(r_0) := \frac{r_0^2}{4\alpha_s \lambda_{\mathrm{N}}^2}$ be the time at which the one-phase Neumann freezing
   front $s(t) = 2\lambda_{\mathrm{N}}\sqrt{\alpha_s t}$ — where $\lambda_{\mathrm{N}} > 0$ is the unique positive root of
   $\lambda_{\mathrm{N}} e^{\lambda_{\mathrm{N}}^2}\operatorname{erf}(\lambda_{\mathrm{N}}) = \mathrm{St}/\sqrt{\pi}$ and
   $T_s(x, t) = T_a + (T_f - T_a)\operatorname{erf}(x/(2\sqrt{\alpha_s t}))/\operatorname{erf}(\lambda_{\mathrm{N}})$ solves
   $\partial_t T_s = \alpha_s\partial_{xx} T_s$ on $0 < x < s(t)$ with $k_f\partial_x T_s(s(t), t) = \rho_f \lambda s'(t)$ — reaches depth $r_0$.
   Then for every $\mathrm{St} > 0$,

    $$
    t_{\mathrm{Plank},\infty} < t_{\mathrm{Neumann}}(r_0),
    $$

    and as $\mathrm{St} \to 0^+$,

    $$
    \lambda_{\mathrm{N}}^2 = \frac{\mathrm{St}}{2}\left(1 - \frac{\mathrm{St}}{3} + O(\mathrm{St}^2)\right), \qquad \frac{t_{\mathrm{Neumann}}(r_0)}{t_{\mathrm{Plank},\infty}} = 1 + \frac{\mathrm{St}}{3} + O(\mathrm{St}^2) \longrightarrow 1.
    $$

## Depends on

- [Plank's quasistatic freezing-time formula for symmetric bodies](planks-quasistatic-freezing-time-formula.md)
- [Minimum freezing time from a latent-energy account](minimum-freezing-time-from-a-latent-energy-account.md)
- [Heat equation](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/README.md)
- [Complementary error function](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc.md)

## Proof depends on

- [Plank's quasistatic freezing-time formula for symmetric bodies](planks-quasistatic-freezing-time-formula.md)
- [Minimum freezing time from a latent-energy account](minimum-freezing-time-from-a-latent-energy-account.md)
- [Heat equation](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/README.md)
- [Derivative of the complementary error function](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-deriv.md)
- [The complementary error function at zero](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-zero.md)
- [The error-function profile solves the diffusion equation](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/erfc-profile-pde.md)

## Sources

- M. E. Castell-Perez, "Freezing of Food", Chapter 6.1 in N. M. Holden, M. L. Wolfe, J. A. Ogejo and E. J. Cummins (eds.), [*Introduction to Biosystems Engineering*](https://doi.org/10.21061/IntroBiosystemsEngineering) (ASABE and Virginia Tech Publishing, 2020), pp. 11–13, Eq. (15) and Table 5 (Plank's freezing-time formula).
- D. A. Tarzia, [*Relationship between Neumann solutions for two-phase Lamé–Clapeyron–Stefan problems with convective and temperature boundary conditions*](https://doi.org/10.2298/TSCI140607003T), *Thermal Science* **21** (2017), no. 1A, 187–197 ([published PDF](https://thermalscience.rs/pdfs/papers-2015/TSCI140607003T.pdf)), Section 1, eqs. (10)–(17) (the fixed-temperature Neumann freezing solution in the isothermal-liquid limit $T_i = T_f$).
- The lumped latent-energy reduction from [Minimum freezing time from a latent-energy account](minimum-freezing-time-from-a-latent-energy-account.md), the uniform Biot-number factor $1 + \mathrm{Bi}/2$, and the strict inequality and small-Stefan-number expansion comparing $t_{\mathrm{Neumann}}(r_0)$ with $t_{\mathrm{Plank},\infty}$ are derived here.
