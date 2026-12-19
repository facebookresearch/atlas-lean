# Tennekes zero-order convective mixed-layer slab entrainment growth

**Theorem.** In the zero-order slab model with entrainment heat flux $-A_R$ times the surface flux, $A_R > 0$, a convective mixed layer that starts with the self-similar inversion jump deepens as $h(t)^2 - h_0^2 = (2(1 + 2A_R)/\gamma_\theta)\int_0^t H_0\,dt'$, and the jump stays proportional to the depth.

**Model.** Let the free atmosphere have potential temperature $\theta_{+}(z) = \theta_{+0} + \gamma_\theta z$ with $\gamma_\theta > 0$, a statically stable layer with positive squared buoyancy frequency as for the [parcel oscillator](../../static-stability-of-a-dry-atmosphere/static-stability-oscillator.md). A well-mixed layer of depth $h(t) > 0$ has potential temperature $\theta_m(t)$ and a jump $\Delta\theta = \theta_{+}(h) - \theta_m > 0$ at its top. The surface kinematic heat flux $H_0(t) > 0$ is continuous, and the fixed-entrainment-ratio closure sets the flux at the top to $-A_R H_0$ with constant $A_R > 0$. Without subsidence, radiation or horizontal advection, the zero-order slab equations are

$$
h\,\frac{d\theta_m}{dt} = (1 + A_R)\,H_0, \qquad \Delta\theta\,\frac{dh}{dt} = A_R H_0, \qquad \frac{d\Delta\theta}{dt} = \gamma_\theta\frac{dh}{dt} - \frac{d\theta_m}{dt}.
$$

**Statement.** Let the initial state be self-similar, $\Delta\theta(0) = \beta\gamma_\theta h_0$ with $\beta = A_R/(1 + 2A_R)$ and $h_0 > 0$. Then for all $t \ge 0$, $\Delta\theta(t) = \beta\gamma_\theta h(t)$ and

$$
h(t)^2 - h_0^2 = \frac{2(1 + 2A_R)}{\gamma_\theta}\int_0^t H_0(t')\,dt' .
$$

**Proof.** With the ansatz $\Delta\theta = \beta\gamma_\theta h$, the second equation reads $h\,dh/dt = A_R H_0/(\beta\gamma_\theta) = (1 + 2A_R)H_0/\gamma_\theta$, and the third, using the first, reads $(1 - \beta)\gamma_\theta h\,dh/dt = (1 + A_R)H_0$, the same equation because $(1 + A_R)/(1 - \beta) = 1 + 2A_R$. This ODE has a solution with $h$ increasing and $h, \Delta\theta > 0$ for all $t \ge 0$; the system is locally Lipschitz while $h, \Delta\theta > 0$, so it is the unique solution.

**The case $A_R = 0$.** It is not a regular substitution in the positive-jump problem. A finite jump $\Delta\theta > 0$ with no entrainment gives $dh/dt = 0$: the layer warms without deepening, and this branch persists only while $\Delta\theta(t) = \Delta\theta(0) - \int_0^t H_0\,dt'/h_0$ remains positive. Zero-jump encroachment, $\theta_m = \theta_{+}(h)$ at all times, is a separate model, in which $h\,d\theta_m/dt = H_0$ and $d\theta_m/dt = \gamma_\theta\,dh/dt$ give $h^2 - h_0^2 = (2/\gamma_\theta)\int_0^t H_0\,dt'$.

This is a derived solution of the zero-order fixed-entrainment-ratio model; values of $A_R$ near $0.2$ are commonly used.

## Depends on

- [Acceleration of a displaced parcel is minus N² times its displacement](../../static-stability-of-a-dry-atmosphere/static-stability-oscillator.md)

## Proof depends on

None.

## Sources

- H. Tennekes, A model for the dynamics of the inversion above a convective boundary layer, J. Atmos. Sci. 30 (1973), 558–567, [DOI:10.1175/1520-0469(1973)030<0558:AMFTDO>2.0.CO;2](https://doi.org/10.1175/1520-0469%281973%29030%3C0558:AMFTDO%3E2.0.CO;2)
