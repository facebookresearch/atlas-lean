# Local stability and Hopf and Bogdanov–Takens bifurcations in a quorum-sensing bacteria model

**Model.** With the autoinducer concentration held constant, the rescaled densities of motile bacteria $u \ge 0$ and static bacteria $v > 0$ obey

$$\dot u = f(u,v) = \frac{u^2}{v(1 + K u^2)} + a - b u, \qquad \dot v = g(u,v) = u^2 + a e - v,$$

with saturation constant $K > 0$, bacterial decay parameter $b > 0$, and production parameters $a, e > 0$ (the product $ae$ depends only on the bacterial response to the autoinducer). This is an activator–inhibitor system with saturating autocatalysis, the constant-autoinducer reduction of a three-component model in which the autoinducer is also dynamic.

**Proposition (local stability).** At a positive steady state $(u_*, v_*)$ put

$$\mathcal{J} = \frac{2u_*}{v_*(1 + K u_*^2)^2}, \qquad \Theta = \mathcal{J} - \frac{2u_*^3}{v_*^2(1 + K u_*^2)}.$$

The Jacobian has trace $\mathcal{J} - b - 1$ and determinant $b - \Theta$ (this corrects arXiv:2409.02764, which prints $\det J = b - (1 - u_*^2/[v_*(1 + K u_*^2)])\mathcal{J}$ in the paragraph before its local-stability proposition (whose three conditions use that expression); direct differentiation of the source's Jacobian gives $b - \Theta$, which differs whenever $K > 0$), hence:
1. if $\mathcal{J} < b + 1$ and $b > \Theta$, the steady state is locally asymptotically stable;
2. if $\mathcal{J} > b + 1$ and $b > \Theta$, it is a repeller;
3. if $b < \Theta$, it is a saddle.

**Theorem (Hopf).** At a positive equilibrium where the trace of the Jacobian vanishes, its determinant is positive and the first Lyapunov coefficient $l_1 \neq 0$, the system undergoes a codimension-one Hopf bifurcation: supercritical with a stable limit cycle if $l_1 < 0$, subcritical with an unstable one if $l_1 > 0$.

**Theorem (Bogdanov–Takens).** Let $(U, V)$ be a positive equilibrium in

$$\Omega_{BT} = \big\{(u,v) \in \mathbb R_{>0}^2 : -2u^5 + v^3 > 0,\ 2u^3 - v^2 > 0,\ -2u^5 + v^3 - u^3v > 0,\ (u^2 - v)(2u^5 + u^3v - v^3) > 0,\ 4u^5 - u^3v - 6u^2v^2 + 4v^3 \ne 0\big\},$$

and let $(b^*, K^*)$ be the positive parameter values at which the Jacobian at $(U, V)$ is nilpotent (a double zero eigenvalue of geometric multiplicity one). The last condition in $\Omega_{BT}$ makes the map $(u, v, b, K) \mapsto (f, g, \operatorname{tr}, \det)$ regular at $(U, V, b^*, K^*)$ (transversality). If moreover the two normal-form coefficients are nonzero, the system undergoes a codimension-two Bogdanov–Takens bifurcation at $(b^*, K^*)$ (numerically, the source finds saddle-node, Hopf and homoclinic curves meeting at a Bogdanov–Takens point in the $(b, e)$ plane).

In the full three-component model the corresponding oscillations break up through Shilnikov homoclinic bifurcations, which produce chaotic quorum-sensing dynamics.

## Sources

- M. Harris, V. Rivera-Estay, P. Aguirre and V. F. Breña-Medina, "Multiple local and global bifurcations and their role in quorum sensing dynamics", *The ANZIAM Journal* 67 (2025), e17, <https://doi.org/10.1017/s1446181125000100>. Preprint version: arXiv:2409.02764v3 (2024), Section 3 (system (10), Proposition 1 with the determinant as printed before it, Proposition 2), Section 4.2 (Theorem 3), Section 4.3 (Lemmas 4–6 and Theorem 7), Section 4, Fig. 4, and Section 5 (3D system), <https://doi.org/10.48550/arXiv.2409.02764>.
