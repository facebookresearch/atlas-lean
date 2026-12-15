# Three-node network model of blood flow with hematocrit transport

This page defines a model of unsteady blood flow in a small capillary network in which the red cells change the
viscosity of each vessel and are carried along the vessels with a delay. The model is built from three ingredients:
flow in one vessel, transport of hematocrit along it, and rules at the junctions.

**One vessel.** A vessel is a straight cylinder of length $L > 0$ and diameter $D > 0$, with coordinate $x$ running from its
entrance $x_0$ to its end $x_L = x_0 + L$, oriented, as in the source, so that the pressure at $x_0$ is higher than at
$x_L$. Inertia is neglected
and the flow obeys Poiseuille's law averaged over the vessel,

$$\Delta p(t) = \bar R(t) \, Q(t), \qquad \bar R(t) = \frac{128}{\pi} \frac{\bar\mu(t) L}{D^4}, \qquad
\bar\mu(t) = \frac{1}{L} \int_{x_0}^{x_L} \mu(H(x, t), D) \, dx,$$

where $Q(t)$ is the volumetric flow rate, $\Delta p(t) = p(x_0, t) - p(x_L, t)$ the pressure drop, $H(x, t)$ the discharge
hematocrit (the ratio of red-cell flux to total flow) and $\mu(H, D) > 0$ a given apparent-viscosity function of hematocrit
and diameter. Red cells move with the mean blood velocity (plug flow, the Fåhræus effect neglected), so the hematocrit is
transported by

$$\frac{\partial H}{\partial t} + U(t) \frac{\partial H}{\partial x} = 0, \qquad U(t) = \frac{4 Q(t)}{\pi D^2}.$$

The model's outlet transport rule states that the hematocrit leaving the vessel is the hematocrit
that entered it one transit time earlier,

$$H(x_L, t) = H(x_0, t - \tau(t)), \qquad \text{where } \tau(t) \text{ is defined by } \int_{t - \tau(t)}^{t} U(s) \, ds = L,$$

while, as long as $\int_0^t U(s) \, ds < L$, the outlet carries initial data, $H(x_L, t) = H(x_L, 0)$ when the initial
hematocrit of the vessel is spatially uniform, which this page assumes.

This page states the transport rule only for flows whose direction does not change in time; a vessel in which the
velocity changes sign is not covered by this page.

**Page restrictions.** The following are restrictions of this page, not statements of the source: every vessel has
$L > 0$, $D > 0$ and positive viscosity; the initial hematocrit of each vessel is spatially uniform; every flow $Q_j$ is
nonzero and keeps a fixed sign for all times considered, so the orientation above is fixed and $U > 0$; and every
denominator in the junction rules below ($Q_5$, $Q_3$ and the parent flow $Q_2$ or $Q_1$ in the flow ratio) is nonzero.

**Junctions.** At an internal node joining three vessels the flows balance: with all fluxes counted away from the node,
$Q_a + Q_b + Q_c = 0$, and with conductances $K_j = \pi D_j^4 / (128 L \bar\mu_j)$ the node pressure is the weighted mean
$p_0 = (K_a p_a + K_b p_b + K_c p_c) / (K_a + K_b + K_c)$ of the neighbouring pressures. Red cells are conserved but
hematocrit is not. Where two flows converge into a vessel, its entrance hematocrit is fixed by the red-cell balance, for
instance

$$H_5(x_0, t) = \frac{H_2(x_L, t) Q_2(t) + H_3(x_L, t) Q_3(t)}{Q_5(t)}.$$

Where a parent flow divides between two daughter vessels, a splitting rule gives the daughters' entrance hematocrits,
for instance

$$H_3(x_0, t) = \frac{Q_2 H_2}{Q_3} F_3, \qquad H_5(x_0, t) = \frac{Q_2 H_2}{Q_5} F_5, \qquad F_3 + F_5 = 1,$$

evaluated at the parent's end, where the fraction $F_3 = F(\psi)$ of the red-cell flux entering vessel 3 is a given
splitting function of the flow ratio $\psi = Q_3 / Q_2$; a nonlinear $F$ lets the favoured daughter receive a higher
hematocrit than its parent (plasma skimming).

**The network.** Six vessels of common length $L$ form a network with two inlets, one outlet and three internal nodes:
vessel 1 runs from the first inlet and vessel 2 from the second inlet to two different internal nodes, the redundant
vessel 3 joins these two nodes, vessels 4 and 5 lead from them to the third internal node, and vessel 6 leads from there
to the outlet. Vessels 2, 3, 5 and 6 have diameter $D$, and vessels 1 and 4 have diameter $\alpha D$ for a diameter ratio
$\alpha > 0$. The inlet vessels carry the constant hematocrit $H_0$, and the same constant pressure difference $\Delta P$ is
imposed between each inlet and the outlet. The **three-node network model** is the resulting system for the node
pressures, the six flows and the hematocrit in each vessel, with splitting functions $F$ at the node joining vessels 2, 3
and 5 (ratio $Q_3 / Q_2$) and $F^*$ at the node joining vessels 1, 3 and 4 (ratio $Q_3 / Q_1$), whichever node the flow in
vessel 3 leaves.

## Remarks

Background from the source, not part of the definition.

The source obtains the outlet rule by following the characteristics $dx/dt = U(t)$ of the transport equation,
along which $H$ is constant.

The vessel-averaged
hematocrit $\bar H(t) = L^{-1} \int_{x_0}^{x_L} H(x, t) \, dx$ then satisfies

$$\frac{d \bar H}{d t} = \frac{U(t)}{L} \big[ H(x_0, t) - H(x_L, t) \big].$$

In the source the viscosity is the in vivo law of Pries et al. (1994) and the splitting function is the empirical rule of
Pries et al. (1989), which sends no red cells into a daughter whose flow fraction is below a skimming threshold. With
equal inlet pressures the source reports a steady state with no flow in vessel 3. That state is not included in this
restricted definition: at $Q_3 = 0$ some splitting quotients above are undefined, and this page states
no separate zero-flow closure. Through numerical continuation and
the numerical solution of the transcendental eigenvalue problem of its linearization, the source finds that this state
loses stability to steady states with flow in vessel 3, and that these in turn lose stability to self-sustained
oscillations when the branch diameters differ enough. Those findings are computations, not theorems, and the printed
viscosity formula of the source carries inconsistent symbols, so the page leaves the two constitutive functions as
given ingredients.

## Depends on

- [Vessel resistance under Poiseuille's law scales as the inverse fourth power of the radius](../../vessel-resistance-under-poiseuille-s-law.md), for the Poiseuille resistance of a vessel

## Proof depends on

## Sources

- Y. Ben-Ami, G. W. Atkinson, J. M. Pitt-Francis, P. K. Maini and H. M. Byrne, "Structural features of microvascular networks trigger blood
  flow oscillations", *Bulletin of Mathematical Biology* 84(8) (2022), 85,
  <https://doi.org/10.1007/s11538-022-01046-y>: Section 2.1, Eqs. (1), (2), (4), (5) and (7)–(9); Section 2.2, Fig. 1,
  Eqs. (10)–(13), the orientation of each vessel so that the pressure at $x_0$ is the higher one, and the inlet and
  pressure conditions; Sections 3.1–3.4 for the steady states and the numerically computed stability results;
  published version (open access; PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC9270315/>).
