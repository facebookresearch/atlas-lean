# Shear flow and torsion constant of a thin-walled closed cell

This page states Bredt's formulas for a single-cell thin-walled closed section with a smooth simple midline and varying positive wall thickness, in the thin-wall model in which shear stress is tangent to the midline and uniform through the thickness, longitudinal normal-stress gradients are neglected, and the section warps freely. The [uniform-thickness rectangular cell](prismatic-members/closed-cell-torsion-constant-eq.md) is a piecewise-smooth analogue: its four corners fall outside the regularity assumption below.

**Theorem.** Let $\rho : \mathbb{R} \to \mathbb{R}^2$ be a continuously differentiable, $2\pi$-periodic parametrization of the wall midline with $\rho'(p) \ne 0$ for all $p$, and let

$$
A = \frac12 \int_0^{2\pi} \det\big(\rho(p), \rho'(p)\big)\, dp
$$

be its [signed area](../../../Geometry/differential-geometry/curves-and-surfaces/plane-and-space-curves/hopf-s-umlaufsatz/signed-area.md). Assume $\rho$ is injective on $[0,2\pi)$ and $A>0$. Then the midline is a simple closed curve traversed counterclockwise, and $A$ is its enclosed area. Let the wall thickness $t : \mathbb{R} \to (0, \infty)$ be continuous and $2\pi$-periodic, let $G > 0$ be the shear modulus, and put

$$
\Lambda = \int_0^{2\pi} \frac{\lVert \rho'(p) \rVert}{t(p)}\, dp ,
$$

the integral of $ds / t$ around the midline. Suppose the shear flow $q = \tau t$ is a constant $q \in \mathbb{R}$, so that the wall carries the force $q \rho'(p)\, dp$ on the element $dp$, and let

$$
T_O = q \int_0^{2\pi} \det\big(\rho(p) - O, \rho'(p)\big)\, dp
$$

be the moment of these forces about a point $O \in \mathbb{R}^2$. Suppose the section turns at the twist rate $\theta'$ and the shear strain $\gamma = \tau / G$ satisfies the compatibility condition

$$
\int_0^{2\pi} \frac{q}{G\, t(p)}\, \lVert \rho'(p) \rVert\, dp = 2 A\, \theta' .
$$

Then:

1. $T_O = 2 A q$ for every $O$; write $T$ for this torque.
2. $q = T / (2A)$, and the shear stress is $\tau(p) = T / \big(2 A\, t(p)\big)$.
3. $T = G J \theta'$ with the torsion constant $J = 4 A^2 / \Lambda$.

**Proof.** Since $\rho$ is $2\pi$-periodic, $\int_0^{2\pi} \rho'(p)\, dp = \rho(2\pi) - \rho(0) = 0$, so $\int_0^{2\pi} \det(O, \rho'(p))\, dp = 0$ and $T_O = q \int_0^{2\pi} \det(\rho, \rho')\, dp = 2 A q$, which is part 1. Part 2 follows by dividing by $2A > 0$, with $\tau = q / t$. For part 3, the compatibility condition reads $q \Lambda / G = 2 A \theta'$, so $\theta' = T \Lambda / (4 A^2 G)$, that is, $T = G \cdot (4 A^2 / \Lambda) \cdot \theta'$.

The hypothesis that $q$ is constant expresses axial equilibrium of a wall element with no axial stress, and the compatibility condition expresses that the axial warping displacement returns to its value after one circuit of the midline.

## Depends on

- [Signed area of a closed plane curve](../../../Geometry/differential-geometry/curves-and-surfaces/plane-and-space-curves/hopf-s-umlaufsatz/signed-area.md): the cell area $A$

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): $\int_0^{2\pi} \rho' = \rho(2\pi) - \rho(0) = 0$

## Sources

- P. A. Lagace, *16.20 Structural Mechanics*, Handout #3, "Review of 'Basic' Torsion Theory", Massachusetts Institute of Technology, Fall 2002, MIT OpenCourseWare, [course handout](https://ocw.mit.edu/courses/16-20-structural-mechanics-fall-2002/a58ea050460c29f7389ff55e084521ed_ho3.pdf), section "Thin-walled closed sections" (Handout 3-3): shear stress constant through the thickness, shear flow $q = \tau t$, the compatibility relation $\oint \tau\, ds = 2 G K A$ with twist rate $K$ and enclosed area $A$, Bredt's formula $\tau = T / (2 A t)$, and $J = 4 A^2 / \oint ds / t$; also the note that the free-to-warp assumption fails near end constraints.
