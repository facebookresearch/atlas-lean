# Chandrasekhar's onset theorems for rotating and hydromagnetic convection

Chandrasekhar (1961, Ch. III, pp. 76-145; Ch. IV, pp. 146-195) states that rotation about the vertical and a uniform vertical magnetic field both delay the onset of Rayleigh–Bénard convection, that at large Taylor number the critical Rayleigh number grows like the Taylor number to the power two-thirds, and that at large Chandrasekhar number it grows linearly in that number.

Consider a horizontally unbounded Boussinesq layer $0<z<d$ heated from below. The fluid has kinematic viscosity $\nu$, thermal diffusivity $\kappa$, magnetic diffusivity $\eta$, density $\rho$ and expansion coefficient $\alpha$, and the temperature difference across the layer is $\Delta{T}$. Define:

$$
\mathrm{Ra}=\frac{g\alpha\Delta{T}d^3}{\nu\kappa},\qquad\mathrm{Ta}=\frac{4\Omega^2d^4}{\nu^2},\qquad{Q}=\frac{B_0^2d^2}{\mu_0\rho\nu\eta}.
$$

Both boundaries are stress-free and isothermal. Perturbations take the form $f(z)e^{i(k_xx+k_yy)}$, with nondimensional horizontal wavenumber $a=d\sqrt{k_x^2+k_y^2}$. In the hydromagnetic case, the perturbation field also satisfies the idealized condition $\partial_zb_z=0$ at $z=0,d$. Assume the onset is stationary (exchange of stabilities). Chandrasekhar (1961, Ch. III, pp. 76-145; Ch. IV, pp. 146-195) states that this holds in particular when $\mathrm{Pr}=\nu/\kappa\ge1$ in the rotating case and when $\eta\ge\kappa$ in the hydromagnetic case.

1. Rotation $\Omega\hat{\mathbf{z}}$ with no magnetic field. Chandrasekhar (1961, Ch. III, pp. 76-145, with the large-Taylor-number onset on p. 97) states that the marginal curve and its large-rotation asymptotics are:

    $$
    \mathrm{Ra}(a)=\frac{(\pi^2+a^2)^3+\pi^2\mathrm{Ta}}{a^2},\qquad\mathrm{Ra}_c\sim3\Big(\frac{\pi^2}{2}\Big)^{2/3}\mathrm{Ta}^{2/3},\qquad{a_c}\sim\Big(\frac{\pi^2\mathrm{Ta}}{2}\Big)^{1/6}\quad(\mathrm{Ta}\to\infty).
    $$

2. A uniform vertical field $B_0\hat{\mathbf{z}}$ with no rotation. Chandrasekhar (1961, Ch. IV, pp. 146-195) states that the marginal curve and its strong-field asymptotics are:

    $$
    \mathrm{Ra}(a)=\frac{(\pi^2+a^2)\big[(\pi^2+a^2)^2+\pi^2Q\big]}{a^2},\qquad\lim_{Q\to\infty}\frac{\mathrm{Ra}_c}{\pi^2Q}=1,\qquad{a_c}\sim\Big(\frac{\pi^4Q}{2}\Big)^{1/6}.
    $$

In both cases $\mathrm{Ra}_c=\min_{a>0}\mathrm{Ra}(a)$. Chandrasekhar (1961, Ch. III, pp. 76-145; Ch. IV, pp. 146-195) states that setting $\mathrm{Ta}=Q=0$ in either curve recovers $\mathrm{Ra}_c=27\pi^4/4$.

## Depends on

- [Boussinesq nondimensionalization and the Rayleigh number](../../solid-earth-geophysics/rayleigh-number-of-a-convecting-layer/boussinesq-nondimensionalization-and-the-rayleigh-number.md)
- [Critical Rayleigh number between free-slip boundaries](../../solid-earth-geophysics/rayleigh-number-of-a-convecting-layer/critical-rayleigh-number-between-free-slip-boundaries.md)

## Proof depends on

- [Critical Rayleigh number between free-slip boundaries](../../solid-earth-geophysics/rayleigh-number-of-a-convecting-layer/critical-rayleigh-number-between-free-slip-boundaries.md)

## Sources

- Chandrasekhar, S. (1961). *Hydrodynamic and Hydromagnetic Stability*, 1st edition. Clarendon Press, Oxford, Ch. III (Bénard convection in a rotating layer, pp. 76-145; large-Taylor-number onset on p. 97) and Ch. IV (Bénard convection in a vertical magnetic field, pp. 146-195) (not read; unverified).
