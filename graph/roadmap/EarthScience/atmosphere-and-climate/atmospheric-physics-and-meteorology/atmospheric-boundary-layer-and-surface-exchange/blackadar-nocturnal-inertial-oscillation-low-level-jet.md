# Blackadar frictionless nocturnal inertial oscillation and supergeostrophic jet peak

**Theorem.** Once friction vanishes above a nocturnal inversion, the ageostrophic wind rotates as $W(t) = W(0)e^{-ift}$, an inertial oscillation of period $2\pi/|f|$; over a full cycle the wind speed reaches $|V_g| + |W(0)|$, which exceeds the geostrophic speed whenever $W(0) \ne 0$.

**Model.** Above a surface-based inversion, take the turbulent stress divergence to vanish from a decoupling time $t = 0$ on, and take the Coriolis parameter $f \ne 0$, the density $\rho_0 > 0$ and the horizontal pressure gradient $(p_x, p_y)$ to be constant. By [geostrophic balance](../../../geophysical-fluid-dynamics/geostrophic-balance/geostrophic-velocity.md) the geostrophic wind is $u_g = -p_y/(\rho_0 f)$, $v_g = p_x/(\rho_0 f)$, and the frictionless horizontal momentum equations $du/dt = f v - p_x/\rho_0$, $dv/dt = -f u - p_y/\rho_0$ become

$$
\frac{du}{dt} = f\,(v - v_g), \qquad \frac{dv}{dt} = -f\,(u - u_g).
$$

**Statement.** Write $V_g = u_g + iv_g$ and $W = (u - u_g) + i(v - v_g)$. Then $dW/dt = -ifW$, so

$$
W(t) = W(0)\,e^{-ift}, \qquad u + iv = V_g + W(0)\,e^{-ift},
$$

a circular oscillation about the geostrophic wind with period $2\pi/|f|$. Over any complete inertial cycle the speed $|V_g + W(t)|$ has maximum $|V_g| + |W(0)|$ and minimum $\bigl||V_g| - |W(0)|\bigr|$; when $V_g \ne 0$ and $W(0) \ne 0$ the maximum occurs at the times with $\arg W(0) - ft \equiv \arg V_g \pmod{2\pi}$, and when $V_g = 0$ or $W(0) = 0$ the speed is constant. The maximum is supergeostrophic exactly when $W(0) \ne 0$.

**Proof.** Differentiate $W$ and use the two momentum equations: $dW/dt = f(v - v_g) - if(u - u_g) = -ifW$. The speed bounds are the triangle inequality, with equality when $W(t)$ and $V_g$ point the same way or opposite ways.

The model fixes the period but not the clock time of the peak, which depends on the phase of the initial ageostrophic wind $W(0)$, the daytime frictional deficit at decoupling. A nontrivial nighttime speed peak is predicted when $V_g \ne 0$, $W(0) \ne 0$ and the maximum falls within the night; calling it a low-level jet in the vertical also requires the peak to exceed the flow above and below, which this single-level model cannot show; with a subgeostrophic, cross-isobaric daytime wind at sunset, as in the Ekman boundary layer, the peak typically comes several hours later. At $40^\circ$ latitude, $|f| \approx 9.37 \times 10^{-5}\ \mathrm{s^{-1}}$ and the period is about $18.6\ \mathrm{h}$. Frontal and evolving pressure-gradient forcing are outside the model.

## Depends on

- [Off the equator, geostrophic balance determines the velocity](../../../geophysical-fluid-dynamics/geostrophic-balance/geostrophic-velocity.md)

## Proof depends on

- [Off the equator, geostrophic balance determines the velocity](../../../geophysical-fluid-dynamics/geostrophic-balance/geostrophic-velocity.md)

## Sources

- A. K. Blackadar, Boundary layer wind maxima and their significance for the growth of nocturnal inversions, Bull. Amer. Meteor. Soc. 38 (1957), 283–290, [DOI:10.1175/1520-0477-38.5.283](https://doi.org/10.1175/1520-0477-38.5.283)
