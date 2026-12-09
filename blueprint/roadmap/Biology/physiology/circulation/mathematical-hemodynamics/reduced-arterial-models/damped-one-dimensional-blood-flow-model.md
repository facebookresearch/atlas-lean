# One-dimensional blood-flow model with viscous damping and a power-law tube law

This page defines a cross-section-averaged model of blood flow along a compliant vessel. The unknowns are the
cross-sectional area `$A(x, t) \ge 0$` and the flow rate `$m(x, t) = A(x, t)\,u(x, t)$`, where `$u$` is the axial velocity
averaged over the cross-section. Position and time range over all of `$\mathbb R$`; the area field takes values in
the nonnegative reals, and the flow rate and velocity are real-valued. Fix the constant fluid density `$\rho > 0$`,
the momentum-flux correction coefficient
`$\alpha \ge 1$`, the damping coefficient `$\mu > 0$`, which is proportional to the fluid viscosity, and the tube-law
constants: a reference area `$A_r > 0$`, a wall stiffness `$G_0 > 0$` and an exponent `$\beta > 0$`. The fluid pressure is
given, for `$A \ge 0$`, by the tube law

$$p(A) = G_0 \left( \left( \frac{A}{A_r} \right)^{\beta / 2} - 1 \right).$$

The **one-dimensional blood-flow model with viscous damping** is the system of balance laws, interpreted in the
classical pointwise sense for states with `$A > 0$`,

$$A_t + m_x = 0, \qquad m_t + \alpha \left( \frac{m^2}{A} \right)_x + P(A)_x = -\mu \, \frac{m}{A},$$

with the pressure function, defined for `$A \ge 0$`,

$$P(A) = P_0 A^{\gamma}, \qquad P_0 = \frac{\beta G_0}{(\beta + 2) \rho A_r^{\beta / 2}}, \qquad \gamma = \frac{\beta}{2} + 1 > 1.$$

At every positive-area point, the indicated partial derivatives must exist. The spatial derivative of
`$m^2/A$` is the derivative of a real function agreeing with this partial flux throughout a spatial neighborhood
of `$x$`, with `$t$` fixed; this neighborhood consists of positive-area states. A triple `$(A,m,u)$` is a classical
solution precisely when the flow–velocity relation holds everywhere and these derivative conditions and balance
laws hold at every positive-area point. The inequality `$\gamma > 1$` follows from `$\beta > 0$` and the displayed
definition of `$\gamma$`.

The state `$A = 0$` is called vacuum; there the flux term `$m^2 / A$` and the damping term
`$m / A$` are not defined by these formulas, and the source assigns them no value. No balance law is imposed at vacuum.

## Sources

- T. Li and K. Zhao, "Global existence and long-time behavior of entropy weak solutions to a quasilinear hyperbolic
  blood flow model", *Networks and Heterogeneous Media* 6(4) (2011), 625–646, <https://doi.org/10.3934/nhm.2011.6.625>:
  Section 1, system (1), the tube law $p(A)$, the conservative form (2), the pressure function (3), the characteristic
  speeds and the definition of vacuum, pp. 626–627; published version.
