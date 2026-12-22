# Thermal efficiency of the ideal Rankine cycle from the state enthalpies

In the ideal Rankine cycle, a working fluid passes in turn through a pump (states 1 to 2), a boiler (2 to 3), a turbine (3 to 4) and
a condenser (4 back to 1). Let $h_1, h_2, h_3, h_4$ be real numbers, the specific enthalpies of the fluid at the four states, and let
$w_p$, $q_{\mathrm{in}}$, $w_t$, $q_{\mathrm{out}}$ be real numbers: the work done on the fluid by the pump, the heat received in the
boiler, the work done by the fluid on the turbine and the heat given up in the condenser, each per unit mass of fluid. Assume the
steady-flow energy balance of each component with kinetic and potential energy changes neglected, for an adiabatic pump and turbine and
for a boiler and condenser that exchange no shaft work:

$$w_p = h_2 - h_1, \qquad q_{\mathrm{in}} = h_3 - h_2, \qquad w_t = h_3 - h_4, \qquad q_{\mathrm{out}} = h_4 - h_1 .$$

Then the net work per unit mass, $w_{\mathrm{net}} = w_t - w_p$, satisfies

$$w_{\mathrm{net}} = (h_3 - h_4) - (h_2 - h_1) = q_{\mathrm{in}} - q_{\mathrm{out}} .$$

If moreover $q_{\mathrm{in}} > 0$, the thermal efficiency $\eta = w_{\mathrm{net}} / q_{\mathrm{in}}$ satisfies

$$\eta = \frac{(h_3 - h_4) - (h_2 - h_1)}{h_3 - h_2} = 1 - \frac{h_4 - h_1}{h_3 - h_2} .$$

No sign is assumed for $w_p$, $w_t$ or $q_{\mathrm{out}}$; only the efficiency needs $q_{\mathrm{in}} > 0$.

## Depends on

None.

## Proof depends on

None.

## Informally uses

- [Open first law with kinetic and potential energy](../../../Physics/thermodynamics-and-heat-transfer/thermodynamic-systems-and-cycles/open-first-law-with-kinetic-and-potential-energy.md): its steady case, with one inlet and one outlet of equal mass flow and the stream kinetic and potential terms dropped, gives the four component balances once divided by the mass flow.

## Sources

- E. M. Greitzer, Z. S. Spakovszky and I. A. Waitz, *16.Unified: Thermodynamics and Propulsion*, MIT course notes, version 6.2, fall 2008, <https://web.mit.edu/16.unified/www/FALL/thermodynamics/notes/notes.html>: Section 2.5.2, Equation (2.11) and the per-unit-mass form after it, for the steady flow energy equation; Section 8.6, for the heat received $h_d - h_a$ along the constant-pressure heating, the heat rejected $h_f - h_e$ (negative in the notes' sign convention), and the two forms of the thermal efficiency of the ideal Rankine cycle with superheating (Figure 8.13), the second in terms of turbine and pump work; the notes' states $f, a, d, e$ are states $1, 2, 3, 4$ here, and the positive rejected heat $q_{\mathrm{out}}$ is this page's convention.
- M. J. Moran and H. N. Shapiro, *Fundamentals of Engineering Thermodynamics*, 6th edition, Wiley, 2008, for vapour power cycles (not read; unverified).
