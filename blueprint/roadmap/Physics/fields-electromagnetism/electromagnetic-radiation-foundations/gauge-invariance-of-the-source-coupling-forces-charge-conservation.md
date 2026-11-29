# Gauge invariance of the source coupling is equivalent to charge conservation

The coupling $\int (-\rho\phi + J\cdot A)$ of the potentials to given sources is unchanged by every compactly supported gauge transformation exactly when the sources satisfy the continuity equation $\partial_t\rho + \nabla\cdot J = 0$.

Let $\rho : \mathbb R \times \mathbb R^3 \to \mathbb R$ and $J : \mathbb R \times \mathbb R^3 \to \mathbb R^3$ be continuously differentiable. For potentials $(\phi, A)$ that are continuous, put

$$S_{\mathrm{int}}^K[\phi, A] = \int_K \big(-\rho\,\phi + J\cdot A\big)\, dx\, dt$$

over a compact set $K \subset \mathbb R \times \mathbb R^3$. Then the following are equivalent:

1. for every $\chi \in C_c^\infty(\mathbb R \times \mathbb R^3)$ and every compact $K$ containing the support of $\chi$, $S_{\mathrm{int}}^K[\phi - \partial_t\chi,\ A + \nabla\chi] = S_{\mathrm{int}}^K[\phi, A]$ for all continuous $(\phi, A)$;
2. $\int \big(\rho\,\partial_t\chi + J\cdot\nabla\chi\big)\, dx\, dt = 0$ for every $\chi \in C_c^\infty$;
3. $\partial_t\rho + \nabla\cdot J = 0$ everywhere.

Consequently, the Euler–Lagrange equations of the Maxwell action with the source term can only have solutions when the sources are conserved; conversely, the inhomogeneous Maxwell equations imply the continuity equation for their sources. In covariant notation, with $J^\mu = (c\rho, J)$, condition 3 is $\partial_\mu J^\mu = 0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

This is a formalization task.

- Existing Lean: Physlib defines the source coupling [`ElectromagneticPotential.freeCurrentPotential`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Dynamics/Lagrangian.lean#L88) as $\langle A, J\rangle$ in the Minkowski product, the gauge transformation [`ElectromagneticPotential.gaugeTransform`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Kinematics/GaugeTransformation.lean#L242), and variations through compactly supported test functions. PhyslibAlpha proves that the inhomogeneous equations give the continuity equation, [`Electromagnetism.ThreeDimension.continuityEquation`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Electromagnetism/BoxChargeConservation.lean#L218).
- Acceptance: the equivalence 2 ⇔ 3 is proved with compactly supported test functions, by integrating by parts and applying the fundamental lemma of the calculus of variations, and is stated for the Physlib coupling in its own sign conventions.

## Sources

- D. Tong, *Lectures on Electromagnetism*, University of Cambridge, [Section 5, “Electromagnetism and Relativity”](https://www.damtp.cam.ac.uk/user/tong/em/em4.pdf), Section 5.2, “Conserved currents”, Eq. (5.10), and Section 5.3.1.
- J. Branson, *Quantum Physics 130A lecture notes*, University of California, San Diego, [“The Lagrangian for Electromagnetic Fields”](https://quantummechanics.ucsd.edu/ph130a/130_notes/node452.html).
