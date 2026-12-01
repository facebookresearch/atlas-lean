# Components of a surfactant-laden liquid-plug propagation model

This page states the components of the model: the normal capillary force is an input whose sign the source does not
settle (held clause below), so the stated components do not form a closed model.

A liquid plug lies in a rigid axisymmetric tube of radius $R^* > 0$ whose wall is coated by a liquid film, between a trailing
and a leading air finger, and is driven by a constant pressure difference $\Delta p^* = p_1^* - p_2^*$ between them. Gas
and liquid are incompressible Newtonian fluids; with the gas indicator $I = 1$ in the gas and $0$ in the liquid, density
and viscosity are $\rho^* = \rho_g^* I + \rho_l^*(1 - I)$ and $\mu^* = \mu_g^* I + \mu_l^*(1 - I)$. The velocity
$\mathbf u^*$ and pressure $p^*$ satisfy $\nabla^* \cdot \mathbf u^* = 0$, the material properties are carried with the
flow,

$$\frac{D\rho^*}{Dt^*} = 0, \qquad \frac{D\mu^*}{Dt^*} = 0, \qquad \frac{D D_c^*}{Dt^*} = 0, \qquad \frac{D}{Dt^*} = \frac{\partial}{\partial t^*} + \mathbf u^* \cdot \nabla^*,$$

which carries the interface with the fluid, and

$$\frac{\partial \rho^* \mathbf u^*}{\partial t^*} + \nabla^* \cdot (\rho^* \mathbf u^* \mathbf u^*) = -\nabla^* p^* + \nabla^* \cdot \mu^*\bigl(\nabla^* \mathbf u^* + \nabla^* \mathbf u^{*T}\bigr) + \int_{A^*} \bigl(\mathbf F_n^* + \nabla_s^* \sigma^*(\Gamma^*)\bigr)\, \delta(\mathbf x^* - \mathbf x_f^*)\, dA^*,$$

where the integral is over the interface, $\mathbf F_n^*$ is the normal capillary force per unit area of interface,
$\nabla_s^* \sigma^*$ is the tangential (Marangoni) force, $\mathbf n$ is the unit normal pointing from the liquid into the
gas, and
$\nabla_s^* = \nabla^* - \mathbf n(\mathbf n \cdot \nabla^*)$. The surface tension depends on
the interfacial surfactant concentration $\Gamma^*$ through

$$\frac{\sigma^*}{\sigma_s^*} = \begin{cases} 1 - \beta\, \Gamma^*/\Gamma_\infty^*, & \Gamma^* < \Gamma_\infty^*, \\ (1 - \beta) \exp\Bigl[\frac{\beta}{1 - \beta}\bigl(1 - \Gamma^*/\Gamma_\infty^*\bigr)\Bigr], & \Gamma^* \ge \Gamma_\infty^*, \end{cases}$$

with clean-interface surface tension $\sigma_s^* > 0$, elasticity number $\beta \in (0, 1)$ and maximum equilibrium
concentration $\Gamma_\infty^* > 0$. On an interface element of area $A^*$,

$$\frac{1}{A^*} \frac{D(\Gamma^* A^*)}{Dt^*} = D_s^*\, \nabla_s^{*2} \Gamma^* + \dot S_\Gamma^*, \qquad \dot S_\Gamma^* = \begin{cases} k_a^* C_s^* (\Gamma_\infty^* - \Gamma^*) - k_d^* \Gamma^*, & \Gamma^* < \Gamma_\infty^*, \\ -k_d^* \Gamma^*, & \Gamma^* \ge \Gamma_\infty^*, \end{cases}$$

where $C_s^*$ is the bulk concentration next to the interface, $k_a^*, k_d^* > 0$, and the densities, viscosities and
diffusivities $\rho_g^*, \rho_l^*, \mu_g^*, \mu_l^*, D_s^*, D_c^*$ are positive (the positivity of the last six is a page
restriction). The bulk concentration $C^*$ in the
liquid satisfies

$$\frac{\partial C^*}{\partial t^*} + \nabla^* \cdot (C^* \mathbf u^*) = \nabla^* \cdot (D_c^* \nabla^* C^*), \qquad \dot S_\Gamma^* = -D_c^*\, \mathbf n \cdot \nabla^* C^* \ \text{at the interface}.$$

**Held clause: the normal capillary force.** The source prints $\mathbf F_n^* = \sigma^*(\Gamma^*)\, \kappa^*\, \mathbf n$
with $\kappa^*$ "twice the mean curvature of the interface" and $\mathbf n$ "a unit vector normal to the interface", and
fixes neither the sign convention of $\kappa^*$ nor the orientation of $\mathbf n$ in the momentum equation; nothing in the
source settles them, so this page does not state the sign of $\mathbf F_n^*$. The tangential force, the surface equation
of state and the surfactant equations do not depend on that convention, and the orientation of $\mathbf n$ in the
exchange condition above is fixed by that condition itself: the diffusive flux density of bulk surfactant is
$-D_c^* \nabla^* C^*$, and its component along the normal leaving the liquid, $-D_c^*\, \mathbf n \cdot \nabla^* C^*$, is
the rate at which surfactant reaches the interface, which must equal the adsorption source $\dot S_\Gamma^*$. Initially the
fluid is at rest, the plug of length $L_{pi}^*$ has hemispherical menisci, the films ahead and behind have equal
thickness, the bulk concentration is $C_0^*$ and the interface is in equilibrium with it; no slip holds at the wall and the
bulk concentration far ahead in the precursor film is held at $C_0^*$.

## Depends on

## Proof depends on

## Sources

- M. Muradoglu, F. Romanò, H. Fujioka and J. B. Grotberg, "Effects of surfactant on propagation and rupture of a liquid plug in a tube", *Journal of Fluid Mechanics* 872 (2019), 407–437, <https://doi.org/10.1017/jfm.2019.333>; PubMed Central author manuscript full text (JATS with MathML) read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC6913541/>, Section 2 (one-field momentum equation (2.1) with the surface-tension force (the sign of its normal part held, as explained in the statement), (2.2)–(2.3), the advection of material properties (2.4), (2.5)–(2.6), surface equation of state (2.7), interfacial surfactant equation (2.8)–(2.9), bulk equation (2.10)–(2.11) with $D_{co}^* = D_c^*(1 - I)$ and exchange condition (2.12)) and Section 3, "Problem statement" (geometry, driving pressure, initial and boundary conditions, scalings). The source does not state the orientation of $\mathbf n$; the orientation stated here is derived from (2.12) as explained in the statement. The adsorption-layer treatment (2.13) and the rupture criterion at a grid-size threshold are numerical devices of the paper and are not part of the model stated here; its results on wall pressure, shear stress and rupture delay with surfactant are numerical.
