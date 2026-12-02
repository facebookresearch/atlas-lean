# Mean-shear-stress radius adaptation in a parallel two-vessel loop

This page defines a model in which vessel radii adapt to the mean wall shear stress, in the simplest network with a
loop: two vessels in parallel between the same pair of nodes. Each vessel $i \in \{1, 2\}$ has unit length and radius
$r_i \ge r_{\min}$, where $r_{\min} > 0$ is a fixed minimum radius. Its hydraulic conductance is $\kappa_i = \kappa(r_i)$
for a given conductance–radius relationship $\kappa$, positive for positive radii. A constant total inflow $Q > 0$ enters the loop, and the mean wall shear stress of vessel $i$ is

$$\tau_i = \frac{Q \, r_i}{2 (\kappa_1 + \kappa_2)}, \qquad i = 1, 2.$$

Fix a rate constant $C \ne 0$ (the restriction $C \ne 0$ is this page's; the source does not state one) and a target
mean shear stress $\bar\tau$, the same for both vessels. The
**mean-shear-stress adaptation dynamics** is the system of ordinary differential equations

$$\frac{d r_i}{d t} = C \, (\tau_i - \bar\tau)(r_i - r_{\min}), \qquad i = 1, 2.$$

A **symmetric
equilibrium** is a common radius $r^* > r_{\min}$ such that $r_1 = r_2 = r^*$ is an equilibrium, that is,
$\tau_1 = \tau_2 = \bar\tau$ there.

## Remarks

Background from the source, not part of the definition.

With these conductances the flow through vessel $i$ is $\kappa_i$ times the common pressure drop across the loop, so it carries $Q \kappa_i / (\kappa_1 + \kappa_2)$. For a vessel of length $L$ and radius $r$ with pressure drop $\Delta P$, the mean wall shear stress is $\tau_{\mathrm{MSS}} = \Delta P \, r / (2 L)$; in the loop this gives the shear-stress formula of the definition.

The sign of $C$ says whether a vessel whose shear stress exceeds the target grows ($C > 0$) or shrinks ($C < 0$). Because of the factor
$r_i - r_{\min}$, the right-hand side of the equation for $r_i$ vanishes when $r_i = r_{\min}$, a state the source reads as a
pruned vessel; this page makes no invariance claim for an arbitrary $\kappa$.

In the source the conductance comes from a model of red blood cells moving in single file and the mean shear stress
from a force balance on the vessel wall; the definition here keeps only what the stability computation uses, a
conductance–radius relationship and the mean-shear-stress formula.

## Depends on

## Proof depends on

## Sources

- Y. Qi, S.-S. Chang, Y. Wang, C. Chen, K. I. Baek, T. Hsiai and M. Roper, "Hemodynamic regulation allows stable growth of microvascular networks", *Proceedings of the National
  Academy of Sciences* 121(9) (2024), e2310993121, <https://doi.org/10.1073/pnas.2310993121>: Materials and Methods,
  mean shear stress (Eq. 4) and the mean-shear-stress adaptation law (Eq. 5) with $r_{\min}$; Results, the parallel
  two-vessel network with unit-length vessels, constant inflow $Q$, flow split $Q \kappa_i / (\kappa_1 + \kappa_2)$ and
  shear stress $\tau_i$; published version (PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC10907248/>).
