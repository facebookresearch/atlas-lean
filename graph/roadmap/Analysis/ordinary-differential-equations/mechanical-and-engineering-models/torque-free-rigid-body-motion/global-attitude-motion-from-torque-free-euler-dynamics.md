# Global existence of torque-free rigid-body attitude motion

This node covers the torque-free attitude initial-value problem. Let $I$ be a symmetric positive-definite $3 \times 3$ inertia matrix.
For every $\omega_0 \in \mathbb{R}^3$ and $R_0 \in SO(3)$ the system

$$I\dot\omega + \omega \times (I\omega) = 0, \qquad \dot R = R\,[\omega]_\times, \qquad \omega(0) = \omega_0, \ R(0) = R_0,$$

where $[\omega]_\times$ is the skew matrix of $\omega$, has a unique solution defined for all $t \in \mathbb{R}$. Along it the kinetic energy
$\tfrac12\omega\cdot I\omega$ and $|I\omega|$ are constant, the inertial angular momentum $R\,I\omega$ is constant, and $R(t) \in SO(3)$ for all $t$.

## Depends on

- [Classical solution of a first-order initial value problem](../../existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/solution-of-a-first-order-initial-value-problem.md)
- [Positive definite matrix](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Cross](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md): $[\omega]_\times$ acts by $v\mapsto\omega\times v$.
- [First integrals from a vanishing Lie derivative](../../stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/first-integrals-from-a-vanishing-lie-derivative.md): for the energy, squared momentum, and the entries of $RR^{\mathsf T}$ and $R I\omega$.

## Proof depends on

- [A positive definite inertia determines the angular acceleration](../../../../Physics/classical-mechanics/rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/euler-solve-iff.md): take zero torque.
- [Locally Lipschitz On of is Open](../../dependence-on-initial-data/locally-lipschitz-on-of-is-open.md): the coupled vector field in the ambient coordinates is polynomial.
- [Picard–Lindelöf theorem with an explicit existence interval](../../existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md): local existence and uniqueness.
- [Inner self cross](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/inner-self-cross.md): for kinetic energy.
- [Inner cross self](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/inner-cross-self.md): for squared momentum.
- [Intermediate value theorem](../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): the determinant of an orthogonal path cannot change sign.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): use the minimum of the energy on the unit sphere.
- [The special orthogonal group is compact](../../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/is-compact-special-orthogonal-group.md): for the attitude factor.
- [Time maps of a compact invariant region](../../../fixed-point-theory/equilibria-in-invariant-disks/time-maps-of-a-compact-invariant-region.md): apply in each time direction to the energy sublevel times the rotation group.
- [Solutions of locally Lipschitz ODEs that leave every compact set](../../existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md): the continuation criterion for the maximal solution.

## Expansion

For the coupled equations on the ambient vector space, supply the Lie derivative calculations for the scalar quantities above. Use $RR^{\mathsf T}$ rather than assuming orthogonality during the calculation. Establish invariance of the product of an energy sublevel and $SO(3)$ up to the maximal lifetime for every initial state in that product. Verify the confinement argument also at zero energy. The complete coupled assertion still needs a source or formal proof.

## Sources

- Donald T. Greenwood, [*Principles of Dynamics*](https://books.google.com/books?id=3_NQAAAAMAAJ), second edition, Prentice-Hall, 1988, for Euler’s equations of rigid-body motion (not read; unverified).
- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=204), Graduate Studies in Mathematics 140, AMS, 2012, author’s preliminary version, §6.2, pp. 188 to 189 (maximal integral curve of a continuously differentiable autonomous field); §6.3, pp. 192 to 193, Lemma 6.3 and the compact invariant set observation after (6.17) (continuation in either time direction); §6.6, p. 202, (6.40) and (6.41) and the following paragraph (first integrals). These are general ODE results, not the coupled rigid-body theorem.
