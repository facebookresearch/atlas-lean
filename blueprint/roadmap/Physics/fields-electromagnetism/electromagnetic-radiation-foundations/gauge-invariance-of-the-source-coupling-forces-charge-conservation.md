# Gauge invariance of the source coupling is equivalent to charge conservation

The coupling $\int (-\rho\phi + J\cdot A)$ of the potentials to given sources is unchanged by every compactly supported gauge transformation exactly when the sources satisfy the continuity equation $\partial_t\rho + \nabla\cdot J = 0$.

Let $\rho : \mathbb R \times \mathbb R^3 \to \mathbb R$ and $J : \mathbb R \times \mathbb R^3 \to \mathbb R^3$ be continuously differentiable. For potentials $(\phi, A)$ that are continuous, put

$$S_{\mathrm{int}}^K[\phi, A] = \int_K \big(-\rho\,\phi + J\cdot A\big)\, dx\, dt$$

over a compact set $K \subset \mathbb R \times \mathbb R^3$. Then the following are equivalent:

1. for every $\chi \in C_c^\infty(\mathbb R \times \mathbb R^3)$ and every compact $K$ containing the support of $\chi$, $S_{\mathrm{int}}^K[\phi - \partial_t\chi,\ A + \nabla\chi] = S_{\mathrm{int}}^K[\phi, A]$ for all continuous $(\phi, A)$;
2. $\int \big(\rho\,\partial_t\chi + J\cdot\nabla\chi\big)\, dx\, dt = 0$ for every $\chi \in C_c^\infty$;
3. $\partial_t\rho + \nabla\cdot J = 0$ everywhere.

Consequently, since the Maxwell term $-\tfrac{1}{4\mu_0}F_{\mu\nu}F^{\mu\nu}$ is itself gauge invariant, the action with this source term has a stationary point, that is, a solution of the inhomogeneous Maxwell equations, only when the sources are conserved. In covariant notation, with $J^\mu = (c\rho, J)$, condition 3 is $\partial_\mu J^\mu = 0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The shifted coupling differs from the original by $\int_K (\rho\,\partial_t\chi + J\cdot\nabla\chi)\, dx\, dt$, which gives 1 ⇔ 2. Integrating by parts against a compactly supported $\chi$ turns 2 into $\int \chi\,(\partial_t\rho + \nabla\cdot J)\, dx\, dt = 0$, and the fundamental lemma of the calculus of variations gives 2 ⇔ 3. In covariant form, with $A^\mu = (\phi/c, A)$, the metric $\mathrm{diag}(1, -1, -1, -1)$ and $J^\mu = (c\rho, J)$, the coupling density is $-A_\mu J^\mu$ and the gauge transformation is $A^\mu \mapsto A^\mu - \partial^\mu\chi$.

## Sources

- D. Tong, *Lectures on Electromagnetism*, University of Cambridge, [Section 5, “Electromagnetism and Relativity”](https://www.damtp.cam.ac.uk/user/tong/em/em4.pdf), Section 5.2, “Conserved currents”, the continuity equation (5.10), and Section 5.3.1, the gauge transformations (5.12)–(5.13). These give the ingredients; neither section couples the potentials to sources or states the equivalence.
- J. Branson, *Quantum Physics 130A lecture notes*, University of California, San Diego, [“The Lagrangian for Electromagnetic Fields”](https://quantummechanics.ucsd.edu/ph130a/130_notes/node452.html), the Lagrangian with the source term $j_\mu A_\mu$ and its Euler–Lagrange equations, without the gauge argument.
