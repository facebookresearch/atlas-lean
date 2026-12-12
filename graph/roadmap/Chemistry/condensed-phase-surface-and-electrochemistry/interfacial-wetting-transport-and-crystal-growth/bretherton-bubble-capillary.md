# Bretherton Law for Long Bubbles in Capillary Tubes

A long bubble pushed slowly through a liquid-filled tube of radius $R$ deposits a wall film of thickness $0.643\,R(3\mathrm{Ca})^{2/3}$ and needs an extra pressure drop $4.52(\gamma/R)(3\mathrm{Ca})^{2/3}$, both in the limit $\mathrm{Ca}=\mu U/\gamma\to0$.

Let a long inviscid bubble move at constant speed $U>0$ along a circular tube of radius $R>0$ filled with a Newtonian liquid of viscosity $\mu>0$ that wets the wall completely, with constant surface tension $\gamma>0$ and capillary number $\mathrm{Ca}=\mu U/\gamma$. Assume negligible inertia and gravity, a clean stress-free interface, and a bubble long enough that its middle is a uniform cylinder separated from the wall by a film of thickness $h_\infty$. In the transition regions between the film and the front and rear nearly hemispherical caps, lubrication theory in the bubble frame reduces the film profile to the scaled equation

$$
\eta'''=\frac{\eta-1}{\eta^3},
$$

with $h=h_\infty\eta$ and the axial coordinate scaled by $h_\infty(3\mathrm{Ca})^{-1/3}$, exactly as in the Landau–Levich problem. Matching the curvature of its unique (up to translation) solution, whose second derivative tends to $c_0\approx0.643$, to the cap curvature $1/R$ gives, as $\mathrm{Ca}\to0$,

$$
\frac{h_\infty}{R}=c_0\,(3\mathrm{Ca})^{2/3}(1+o(1))\approx0.643\,(3\mathrm{Ca})^{2/3}.
$$

The pressure drop across the bubble in excess of the static value satisfies

$$
\Delta p=c_1\,\frac{\gamma}{R}\,(3\mathrm{Ca})^{2/3}(1+o(1)),\qquad c_1\approx4.52,
$$

where $c_1$ is determined by the asymptotic constants of the front-meniscus solution and of the oscillatory rear-meniscus solution of the same equation. Mass conservation for the stationary deposited film gives the mean liquid speed $\bar U=U(1-h_\infty/R)^2$, so $(U-\bar U)/U=2h_\infty/R+O((h_\infty/R)^2)$, which is proportional to $\mathrm{Ca}^{2/3}$.

## Context

Bretherton's law is the foundation of two-phase flow in microchannels, segmented-flow reactors, foam and porous-media displacement, controlling the film that mediates mass transfer and the pressure needed to drive bubbles.

## Depends on

- [Landau–Levich–Derjaguin Film-Thickness Law](landau-levich-film-thickness.md)

## Proof depends on

- [Landau–Levich–Derjaguin Film-Thickness Law](landau-levich-film-thickness.md)

## Expansion

In the bubble frame the wall moves at speed $-U$ and the uniform film is in plug motion with the wall; integrating the thin-film Stokes equations with no-slip at the wall and zero shear at the interface, and using the Young–Laplace pressure, gives the same scaled third-order equation as in the parent page, since $h_\infty\ll R$ makes the azimuthal curvature contribution constant to leading order. The front meniscus uses the monotone solution, whose limiting curvature $c_0$ matched to the cap gives $h_\infty$. The rear meniscus uses a solution approaching $\eta=1$ in the opposite direction, which oscillates, and its limiting curvature differs from $c_0$; the pressure jumps across the two caps differ from $2\gamma/R$ by amounts of order $(\gamma/R)(3\mathrm{Ca})^{2/3}$ whose sum gives $c_1$. The speed relation is the flux balance $\pi R^2\bar U=\pi(R-h_\infty)^2U$. Prerequisites are the lubrication approximation in a tube, existence and asymptotics of the front and rear solutions of the third-order ODE, and the matched-asymptotics principle.

## Sources

- [F. P. Bretherton, The motion of long bubbles in tubes, J. Fluid Mech. 10 (1961) 166–188](https://doi.org/10.1017/S0022112061000160)
