# Pressure difference across a narrowing for an ideal fluid

Consider steady flow of an incompressible fluid of density $\rho > 0$, with no viscous forces, through a tube, and
two cross-sections at the same height with pressures $p_1,p_2$, uniform axial speeds $v_1,v_2$ and areas $A_1$ and
$A_2>0$, all real numbers. Assume continuity $A_1v_1=A_2v_2$ and equal Bernoulli heads,
$p_1 + \tfrac12 \rho v_1^2 = p_2 + \tfrac12 \rho v_2^2$. Then

$$p_1 - p_2 = \frac{\rho v_1^2}{2} \left( \frac{A_1^2}{A_2^2} - 1 \right).$$

In particular, if the tube narrows ($A_2 < A_1$) and $v_1 \ne 0$, the pressure in the narrowing is lower,
$p_2 < p_1$, and the fluid is faster there, $|v_2| > |v_1|$.

## Remarks

At two points of equal height on one streamline of a steady inviscid flow, the heads are equal because
[the Bernoulli head is constant along a streamline](../../../Physics/fluid-mechanics/bernoulli-s-theorem-along-a-streamline/bernoulli-along-streamline.md).

The relation neglects viscous losses, which in a tube of uniform cross-section are the whole of the pressure drop under
[Poiseuille's law](vessel-resistance-under-poiseuille-s-law.md), and it neglects unsteadiness, wall compliance and
turbulence. It is not a model of the circulation as a whole, where pressure falls along the vessels as energy is
dissipated; it describes only the local exchange between pressure and speed across a short change of cross-section.

## Sources

- W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1*, OpenStax, 2016: Section 14.5, Fluid Dynamics, equation of continuity $A_1 v_1 = A_2 v_2$ for an incompressible fluid, <https://openstax.org/books/university-physics-volume-1/pages/14-5-fluid-dynamics>.
- W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1*, OpenStax, 2016: Section 14.6, Bernoulli's Equation, "Energy Conservation and Bernoulli's Equation" and "Bernoulli's principle" (derivation assuming an incompressible fluid with no viscous forces; $p_1 + \tfrac12\rho v_1^2 + \rho g h_1 = p_2 + \tfrac12\rho v_2^2 + \rho g h_2$; Bernoulli's principle at equal heights), <https://openstax.org/books/university-physics-volume-1/pages/14-6-bernoullis-equation>.
