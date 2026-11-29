# Pump power and the Poiseuille pipe law

The hydraulic power a pump delivers to a fluid flowing at volumetric rate $Q$, when it raises the fluid's pressure by
$\Delta p_{\mathrm{pump}}$ without changing its speed or its height, is $\dot W = Q\,\Delta p_{\mathrm{pump}}$.
It is force times speed: across a cross-section of area $A$ the pressure rise pushes the fluid with force
$F = \Delta p_{\mathrm{pump}}\,A$, and the fluid crosses it at mean speed $v$ with $Q = A v$, so
$\dot W = F v = \Delta p_{\mathrm{pump}}\,A v = Q\,\Delta p_{\mathrm{pump}}$.
Take Poiseuille's law $\Delta p_{\mathrm{drop}} = 8\mu L Q/(\pi R^4)$, for the inlet-minus-outlet pressure drop
$\Delta p_{\mathrm{drop}} = p_{\mathrm{in}} - p_{\mathrm{out}}$, as the constitutive law of a horizontal tube of length $L > 0$ and radius
$R > 0$ carrying an incompressible fluid of viscosity $\mu > 0$ in laminar flow, with $Q$ signed. The fluid leaves such a
uniform horizontal tube at the speed and height at which it enters, so the condition above holds, and a pump that keeps the
flow $Q$ going through the tube supplies the rise $\Delta p_{\mathrm{pump}} = \Delta p_{\mathrm{drop}}$. Then:

- the pump power $Q\,\Delta p_{\mathrm{drop}} = 8\mu L Q^2/(\pi R^4)$ is nonnegative and vanishes only at $Q = 0$; reversing $Q$
  reverses $\Delta p_{\mathrm{drop}}$;
- tubes in series carrying the same flow have pressure drops that add, with total resistance $\sum_i 8\mu L_i/(\pi R_i^4)$;
- the pump power needed to drive the flow $Q$ through such a series is $Q^2 \sum_i 8\mu L_i/(\pi R_i^4)$.

In steady flow through one tube, the pump power of the first item is also the power the fluid dissipates by viscosity in the
tube, since the fluid's kinetic and potential energy do not change; that energy balance is not part of this result.
The law is stipulated, not derived from the Navier–Stokes equations. Tubes in series are joined by matching pressure and flow
at each junction, so changes of speed where the radius changes, entrance losses and turbulent friction factors are outside
this result.

## Depends on

## Proof depends on

## Sources

- W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1*, OpenStax, 2016: Section 14.7, Poiseuille's law, Equations 14.18 and 14.19, <https://openstax.org/books/university-physics-volume-1/pages/14-7-viscosity-and-turbulence>.
- G. Wolfe et al., *College Physics for AP® Courses 2e*, OpenStax, 2022: Section 12.3, The Most General Applications of Bernoulli's Equation, "Power in Fluid Flow": Equation 12.39, $(P + \tfrac12\rho v^2 + \rho g h)\,Q$ = power, where "$PQ$ is the power supplied to a fluid, perhaps by a pump, to give it its pressure $P$"; Example 12.6 and Equation 12.40, the power of a pump that changes neither the water's speed nor its height is its pressure increase times $Q$, <https://openstax.org/books/college-physics-ap-courses-2e/pages/12-3-the-most-general-applications-of-bernoullis-equation>.
