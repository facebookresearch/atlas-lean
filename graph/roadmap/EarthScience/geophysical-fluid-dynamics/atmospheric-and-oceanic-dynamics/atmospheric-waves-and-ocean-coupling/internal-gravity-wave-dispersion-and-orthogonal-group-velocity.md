# Internal gravity wave dispersion and orthogonality of group and phase velocity

Small-amplitude inertia–gravity waves in a uniformly stratified rotating Boussinesq fluid obey $\omega^2 = (N^2k_h^2 + f^2m^2)/(k_h^2 + m^2)$; their frequencies lie strictly between $\lvert f\rvert$ and $N$, their group velocity is perpendicular to the wavevector, and vertical phase and energy propagate in opposite directions.

Let $f \in \mathbb{R}$ and constant $N > 0$ with $\lvert f\rvert < N$. Consider the linearized inviscid adiabatic Boussinesq equations on an $f$-plane about a resting state,

$$
u_t - fv = -\pi_x, \quad v_t + fu = -\pi_y, \quad w_t = -\pi_z + b, \quad b_t + N^2w = 0, \quad u_x + v_y + w_z = 0,
$$

with $\pi$ the pressure perturbation divided by the reference density, and plane waves proportional to $e^{i(kx + ly + mz - \omega t)}$ with real $(k, l, m)$, $k_h^2 = k^2 + l^2 > 0$, $m \ne 0$, $K^2 = k_h^2 + m^2$ and $\omega > 0$. Then

$$
\omega^2 = \frac{N^2k_h^2 + f^2m^2}{K^2}, \qquad \lvert f\rvert < \omega < N,
$$

the group velocity $\mathbf{c}_g = \nabla_{\mathbf{k}}\omega$ satisfies $\mathbf{c}_g\cdot(k, l, m) = 0$, and its vertical component is

$$
c_{gz} = -\frac{m\,k_h^2(N^2 - f^2)}{\omega K^4},
$$

so $c_{gz}$ and the vertical component $\omega m/K^2$ of the phase velocity have opposite signs. In the excluded limits: $m = 0$ with $k_h > 0$ gives the buoyancy oscillation $\omega = N$ with $\mathbf{c}_g = 0$; $k_h = 0$ with $f \ne 0$ gives the inertial oscillation $\omega = \lvert f\rvert$ with $\mathbf{c}_g = 0$, since $\omega^2 = f^2 + (N^2 - f^2)k_h^2/K^2$ is smooth there; and $k_h = 0$ with $f = 0$ gives $\omega = 0$, which lies outside the propagating branch and where $\omega$ is not differentiable in $(k, l)$.

## Depends on

- [Stable stratification gives a positive squared buoyancy frequency](../../buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-sq-pos.md)
- [Poincare (inertia-gravity) wave dispersion on an f-plane](../../rotating-shallow-water-waves/poincare-inertia-gravity-wave-dispersion.md)

## Proof depends on

- [Stable stratification gives a positive squared buoyancy frequency](../../buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-sq-pos.md)

## Expansion

Eliminating variables gives $(\omega^2 - f^2)m^2 = (N^2 - \omega^2)k_h^2$, which is the dispersion relation; it is a weighted mean of $N^2$ and $f^2$ with positive weights, hence strictly between them. Since $\omega$ is homogeneous of degree zero in $(k, l, m)$, Euler's identity gives $\mathbf{k}\cdot\nabla_{\mathbf{k}}\omega = 0$. Differentiating $\omega^2$ in $m$ gives $2\omega c_{gz} = 2mk_h^2(f^2 - N^2)/K^4$.

## Sources

- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press (2017), Section 7.3, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417)
- B. R. Sutherland, Internal Gravity Waves, Cambridge University Press (2010), Section 3.3, [DOI:10.1017/CBO9780511780318](https://doi.org/10.1017/CBO9780511780318)
- G. K. Vallis, Atmospheric and Oceanic Fluid Dynamics, 2nd ed., Cambridge University Press (2017), Section 7.6, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417)
- B. R. Sutherland, Internal Gravity Waves, Cambridge University Press (2010), Section 3.8, [DOI:10.1017/CBO9780511780318](https://doi.org/10.1017/CBO9780511780318)
