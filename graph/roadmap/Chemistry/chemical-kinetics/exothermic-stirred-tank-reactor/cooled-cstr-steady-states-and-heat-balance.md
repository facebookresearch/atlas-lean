# Steady states and heat balance of the cooled Arrhenius stirred-tank reactor

Consider the nonisothermal [stirred-tank reactor vector field](cstr-field.md) on $(c, T) \in \mathbb{R} \times (0, \infty)$,

$$c' = a\,(c_{\mathrm{in}} - c) - k(T)\,c, \qquad T' = a\,(T_{\mathrm{in}} - T) + b\,k(T)\,c - h\,(T - T_c),$$

with dilution rate $a > 0$, adiabatic temperature-rise coefficient $b \ge 0$, cooling coefficient $h \ge 0$, inlet
concentration $c_{\mathrm{in}} \ge 0$, feed temperature $T_{\mathrm{in}} > 0$, coolant temperature $T_c > 0$, and
[Arrhenius rate constant](arrhenius-rate-constant.md) $k(T) = A e^{-B/T}$ ($A \ge 0$, $B > 0$).

1. **Steady-state reduction and van Heerden heat balance.** A pair $(c, T) \in \mathbb{R} \times (0, \infty)$ is a
   steady state of this vector field (both right-hand sides vanish) if and only if

    $$c = \frac{a\,c_{\mathrm{in}}}{a + k(T)} \qquad\text{and}\qquad Q_{\mathrm{gen}}(T) = Q_{\mathrm{rem}}(T),$$

    where the heat-generation and heat-removal temperature rates are

    $$Q_{\mathrm{gen}}(T) = b\,k(T)\,\frac{a\,c_{\mathrm{in}}}{a + k(T)}, \qquad Q_{\mathrm{rem}}(T) = a\,(T - T_{\mathrm{in}}) + h\,(T - T_c).$$

2. **Unique steady coolant temperature.** When $h > 0$, for every reactor temperature $T > 0$ there is a unique
   real coolant temperature $T_c^{\mathrm{ss}}(T)$ making $\big(a\,c_{\mathrm{in}} / (a + k(T)),\, T\big)$ a steady
   state, namely

    $$T_c^{\mathrm{ss}}(T) = T - \frac{1}{h}\Big(a\,(T_{\mathrm{in}} - T) + Q_{\mathrm{gen}}(T)\Big).$$

## Depends on

- [Vector field of the stirred-tank reactor](cstr-field.md)
- [Arrhenius rate constant](arrhenius-rate-constant.md)

## Proof depends on

- [Concentration balance of the reactor](concentration-rhs.md)
- [Temperature balance of the reactor](temperature-rhs.md)

## Remarks

In the adiabatic case $h = 0$ with $a = c_{\mathrm{in}} = T_{\mathrm{in}} = 1$, this reduces to
[Steady states and an energy invariant of the dimensionless adiabatic reactor](steady-states-of-the-dimensionless-adiabatic-reactor.md).
Unlike the dimensionless adiabatic reactor, when $h > 0$ the thermal relaxation rate $a + h$ exceeds the material
relaxation rate $a$. The algebraic locus $T_c^{\mathrm{ss}}(T)$ may take nonpositive values for extreme $T$, whereas
physical cooling requires $T_c > 0$ as in [The temperature floor is positive](temperature-floor-pos.md).

## Sources

- J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*, 2nd edition, paperback, seventh printing (November 2026), Nob Hill Publishing, <https://sites.engineering.ucsb.edu/~jbraw/chemreacfun/> (printed page numbers): Section 6.3.1, Equations (6.37)–(6.38), p. 289, and Section 6.3.2, Equation (6.39), p. 295 (steady-state material balance and heat-generation versus heat-removal balance, where $\dot Q_g = C_{Ps} Q_{\mathrm{gen}}$ and $\dot Q_r = C_{Ps} Q_{\mathrm{rem}}$).
- J. D. Hedengren, *Exothermic Reactor Simulator for Temperature Control Across an Ignition Boundary*, chapter 2 in *Nonlinear Dynamics, Oscillations, and Stabilization*, volume 7 of *Interactive Control Engineering: Principles and Applications*, Advanced Process Solutions, LLC, 2026, CC BY 4.0, <https://apmonitor.com/apps/books/v07-nonlinear-stabilization/reactor.pdf>: Section 2.4, Equations (2.8)–(2.10), pp. 29–30 (steady concentration, van Heerden split, and the single-valued coolant-temperature locus).
