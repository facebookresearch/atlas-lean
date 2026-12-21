# Tubuloglomerular feedback model with a compliant thick ascending limb

A model of tubuloglomerular feedback (TGF) in one short-loop nephron, with pressure-driven flow along a tubule whose
radius depends on transmural pressure. Position $x$ runs from the loop bend, $x = 0$, to the end of the collecting duct,
$x = L_0$. The thick ascending limb (TAL) is the part $0 \le x \le L$, $L \le L_0$, and the macula densa sits at $x = L$.
The unknowns, functions of $x$ and time $t$, are the tubular fluid pressure $P$, the volume flow $Q$, the luminal radius
$R$ and, along the TAL only, the chloride concentration $C$.

Flow is Poiseuille flow of an incompressible fluid of viscosity $\mu$ in a narrow compliant tube:

$$\frac{\partial P}{\partial x} = -\frac{8\mu}{\pi R^4}\, Q, \qquad
\frac{\partial Q}{\partial x} = -2\pi R\, \frac{\partial R}{\partial P}\, \frac{\partial P}{\partial t}, \qquad 0 \le x \le L_0 .$$

The radius follows the transmural pressure linearly,

$$R(x, t) = \alpha\bigl(P(x, t) - P_e(x)\bigr) + \beta(x),$$

with compliance $\alpha$, extratubular pressure $P_e$ and unpressurized radius $\beta$. Chloride is carried along the TAL,
pumped out by Michaelis–Menten active transport and leaks back by diffusion:

$$\pi R^2\, \frac{\partial C}{\partial t} = -2\pi R\, C\, \frac{\partial R}{\partial t} - Q\, \frac{\partial C}{\partial x}
- 2\pi R_o \left(\frac{V_{\max} C}{K_M + C} + \kappa\,\bigl(C - C_e(x)\bigr)\right), \qquad 0 \le x \le L,$$

with maximal transport rate $V_{\max}$, Michaelis constant $K_M$, backleak permeability $\kappa$, steady-state TAL radius
$R_o$ and interstitial chloride concentration $C_e(x)$.

The boundary data are a fixed inflow concentration $C(0, t) = C_o$, a fixed outflow pressure $P(L_0, t) = P_1$, and an
inflow pressure set by the feedback:

$$P(0, t) = P_0 + K_1 \tanh\bigl(K_2\,(C_{op} - C(L, t - \tau))\bigr).$$

Here $K_1$ is half the range of the pressure response around its reference value $P_0$, $K_2$ is the TGF sensitivity, $\tau$
is the feedback delay, and the target concentration $C_{op}$ is the steady-state chloride concentration at the macula densa
when $P(0, t) = P_0$.

The functions $P_e$, $\beta$ and $C_e$ of $x$ are given model data, with $\beta - \alpha P_e$ continuously differentiable and
$C_e$ continuous (page restrictions).

**Domain (page restrictions).** The page also assumes $\mu > 0$, $R > 0$, $R_o > 0$, $L > 0$, $K_M > 0$ and $C \ge 0$.

**Solution class (page restriction).** $P$, $Q$, $R$ and $C$ are continuously differentiable in $x$ and $t$ on their
domains, and the equations hold pointwise; the source names no function class.

## Expansion

Statement prerequisites:

- [Pump power and the Poiseuille pipe law](../../../../Physics/fluid-mechanics/pipe-and-channel-flow/pipe-flow-networks/pump-power-and-the-poiseuille-pipe-law.md), for Poiseuille flow as the constitutive law
- [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md), for the saturable transport rate

## Context

The model is the source's Eqs. (1)–(5) with the text of its Section 2.1: the domain from the loop bend to the collecting
duct, the boundary data, and the meanings of $K_1$, $K_2$, $C_{op}$ and $\tau$. The source writes the inflow pressure as
$P_0(t) = P(0, t)$ and uses $P_0$ also for the reference value; the page writes $P(0, t)$.

## Sources

- A. T. Layton, "Feedback-mediated dynamics in a model of a compliant thick ascending limb", *Mathematical Biosciences*
  228(2), 185–194 (2010), <https://doi.org/10.1016/j.mbs.2010.10.002>; edition used: the accepted author manuscript in
  PubMed Central, PMC2991496, whose numbering the locators follow: Section 2.1, Eqs. (1)–(5).
