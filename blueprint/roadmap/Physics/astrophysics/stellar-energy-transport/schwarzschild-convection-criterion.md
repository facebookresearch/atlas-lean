# Schwarzschild criterion for convective stability

In a chemically homogeneous layer of ideal gas, a rising blob that expands adiabatically in pressure balance becomes denser than its new surroundings, and sinks back, exactly when the actual temperature gradient is below the adiabatic one, $\nabla < \nabla_{\mathrm{ad}}$.

Consider a layer in hydrostatic equilibrium with gravitational acceleration $g > 0$ and pressure scale height $H_P = -dr/d\ln P > 0$. The gas is ideal, $\rho = \mu m_uP/(k_BT)$, with the same constant $\mu$ inside and outside a displaced element (chemical homogeneity, no ionization change). Let $\nabla = d\ln T/d\ln P$ in the surroundings and $\nabla_{\mathrm{ad}} = (\partial\ln T/\partial\ln P)_s$ the adiabatic gradient. An element starts at rest in equilibrium with its surroundings, rises by $\delta r$, stays in pressure equilibrium and exchanges no heat.

**Theorem.** To first order in $\delta r$, the density excess of the element over its new surroundings is

$$
\frac{\Delta\rho}{\rho} = \big(\nabla_{\mathrm{ad}} - \nabla\big)\frac{\delta r}{H_P},
$$

and the buoyancy acceleration is $-g\,\Delta\rho/\rho$. Hence:

1. the layer is stable (displaced elements return) if and only if $\nabla < \nabla_{\mathrm{ad}}$;
2. (parcel model) if the displacement obeys $\ddot{\delta r} = -g\,\Delta\rho/\rho$ with the first-order density excess above, taking $g$, $H_P$, $\nabla$ and $\nabla_{\mathrm{ad}}$ constant over the displacement and neglecting drag and the motion of the surroundings, then in the stable case $\delta r$ oscillates harmonically with angular frequency $N$, $N^2 = (g/H_P)(\nabla_{\mathrm{ad}} - \nabla)$;
3. if all energy is carried by radiation, $\nabla = \nabla_{\mathrm{rad}}$, and the layer is convective when $\nabla_{\mathrm{rad}} > \nabla_{\mathrm{ad}}$; for a monatomic ideal gas without radiation, $\nabla_{\mathrm{ad}} = 2/5$.

## Depends on

None.

## Proof depends on

None.

## Expansion

At equal pressure and equal $\mu$, $\Delta\rho/\rho = -\Delta T/T$. Along the path the element's temperature changes by $d\ln T_e = \nabla_{\mathrm{ad}}\,d\ln P$ and the surroundings' by $\nabla\,d\ln P$, with $d\ln P = -\delta r/H_P$; subtracting gives $\Delta\ln T = -(\nabla_{\mathrm{ad}} - \nabla)\delta r/H_P$. The buoyancy force per unit mass is $-g\Delta\rho/\rho$, linear in $\delta r$, which gives part 1. Part 2 substitutes the density excess into the parcel equation, giving $\ddot{\delta r} = -N^2\,\delta r$; it is a consequence of the stated parcel model only, and the buoyancy (Brunt–Väisälä) frequency of linear adiabatic oscillation theory, which this model approximates, is a follow-up page. With a composition gradient the criterion becomes Ledoux's, $\nabla_{\mathrm{rad}} < \nabla_{\mathrm{ad}} + \nabla_\mu$, which needs a further page.

## Sources

- O. R. Pols, *Stellar Structure and Evolution*, lecture notes, Utrecht University (September 2011), [chapters 5–6](https://www.astro.ru.nl/~onnop/education/stev_utrecht_notes/chapter5-6.pdf), Section 5.5.1, Eqs. (5.40)–(5.50) and Fig. 5.3 (the criterion), and Section 5.5.2, Eq. (5.54) and the buoyancy acceleration $a = -g\,\Delta\rho/\rho \approx g\,\Delta T/T$ that follows it (the temperature excess of a displaced element).
- Queen's University Belfast, PHY412 *Stellar Structure and Evolution*, [lecture list](https://star.pst.qub.ac.uk/~sjs/teaching/stellarevol/index.html), Lecture 4: convection and conditions for convection.
