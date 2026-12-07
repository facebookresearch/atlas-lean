# Liouville's theorem for Hamiltonian flows

The flow of Hamilton's equations is incompressible: its phase-space velocity field has zero divergence, so the flow preserves Lebesgue measure on phase space and a transported density obeys the Liouville equation.

Let $U \subseteq \mathbb{R}^{2n}$ be open with coordinates $(q, p) = (q_1, \dots, q_n, p_1, \dots, p_n)$, let $I \subseteq \mathbb{R}$ be an open interval and let $H \colon U \times I \to \mathbb{R}$ be of class $C^2$. Hamilton's equations are

$$
\dot q_i = \frac{\partial H}{\partial p_i}(q, p, t), \qquad \dot p_i = -\frac{\partial H}{\partial q_i}(q, p, t), \qquad i = 1, \dots, n .
$$

Write $X_H = (\partial H/\partial p, -\partial H/\partial q)$ for the time-dependent vector field and $\Phi_{t, s}$ for its flow map from time $s$ to time $t$, defined on an open subset of $U$.

1. $\operatorname{div} X_H = \sum_{i} \left( \dfrac{\partial^2 H}{\partial q_i \partial p_i} - \dfrac{\partial^2 H}{\partial p_i \partial q_i} \right) = 0$ on $U \times I$.
2. Wherever $\Phi_{t, s}$ is defined, $\det D\Phi_{t, s} = 1$. Consequently, for every Borel set $D$ contained in the domain of $\Phi_{t, s}$, the image has the same Lebesgue measure: $\lambda^{2n}(\Phi_{t, s}(D)) = \lambda^{2n}(D)$.
3. If $\rho_s \ge 0$ is an integrable density on $U$ and $\rho_t = \rho_s \circ \Phi_{t, s}^{-1}$ on the image, then $\int_{\Phi_{t, s}(D)} \rho_t \, d\lambda = \int_D \rho_s \, d\lambda$; if moreover $\rho(q, p, t) = \rho_t(q, p)$ is $C^1$, it satisfies

    $$
    \frac{\partial \rho}{\partial t} + \sum_{i} \left( \frac{\partial \rho}{\partial q_i} \frac{\partial H}{\partial p_i} - \frac{\partial \rho}{\partial p_i} \frac{\partial H}{\partial q_i} \right) = 0 .
    $$

The sum in part 3 is the Poisson bracket $\{\rho, H\}$ in the convention $\{f, g\} = \sum_i (\partial_{q_i} f\, \partial_{p_i} g - \partial_{p_i} f\, \partial_{q_i} g)$ of Tong's lecture notes (Eq. (4.60)). The [standard Poisson bracket](../../../Geometry/complex-and-symplectic-geometry/liouville-arnold-theorem/poisson-bracket.md) of the graph uses the opposite sign, so in that convention the equation reads $\partial_t \rho = \{\rho, H\}$. Only the $C^2$ regularity of $H$ is used, to make the mixed partial derivatives in part 1 equal.

## Expansion

Part 1 is the symmetry of second derivatives of a $C^2$ function. For part 2, $J(t) = \det D\Phi_{t, s}(x)$ satisfies Jacobi's formula $\dot J = (\operatorname{div} X_H)(\Phi_{t, s}(x), t)\, J$ with $J(s) = 1$, so $J \equiv 1$; the change-of-variables formula then gives the equality of measures. Part 3 follows from the change of variables with unit Jacobian, and differentiating $\rho(\Phi_{t, s}(x), t) = \rho_s(x)$ in $t$ gives the transport equation $\partial_t \rho + X_H \cdot \nabla \rho = 0$, which is the displayed equation. A good set of subgoals: Jacobi's formula for the derivative of a determinant along a flow, the divergence-free lemma, the measure statement via change of variables, and the transport equation. The finite analogue is [reversible deterministic laws on a finite state space](reversible-laws-on-finite-state-spaces.md).

Statement prerequisites:

- [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../../Geometry/complex-and-symplectic-geometry/liouville-arnold-theorem/poisson-bracket.md): the bracket that writes the Liouville equation of part 3

Proof prerequisites:

- [Standard Poisson bracket on $\mathbb{R}^{2n}$](../../../Geometry/complex-and-symplectic-geometry/liouville-arnold-theorem/poisson-bracket.md): the rewriting of the transport equation in part 3

## Sources

- D. Tong, *Classical Dynamics*, [lecture notes](https://www.damtp.cam.ac.uk/user/tong/dynamics/clas.pdf), University of Cambridge, §4.2, Eqs. (4.42)–(4.50) (the phase-space volume is preserved), §4.2.1, Eqs. (4.53)–(4.54) (Liouville's equation; the theorem holds whether or not $\partial H/\partial t = 0$), and §4.3, Eq. (4.60) (the bracket convention).
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in Mathematics 60, Springer, 1989, Chapter 3, §16 (Liouville's theorem). [doi:10.1007/978-1-4757-2063-1](https://doi.org/10.1007/978-1-4757-2063-1)
- L. Susskind and G. Hrabovsky, *The Theoretical Minimum: What You Need to Know to Start Doing Physics*, Basic Books, New York, 2013, ISBN 978-0-465-02811-5, Lecture 9 (the phase-space fluid and the Gibbs–Liouville theorem) and Lecture 10 (Poisson brackets). [publisher series page](https://www.hachettebookgroup.com/series/the-theoretical-minimum/)
- L. Susskind, The Theoretical Minimum, Classical Mechanics (Fall 2011), lecture 7, "Liouville's theorem". [lecture page](https://theoreticalminimum.com/courses/classical-mechanics/2011/fall/lecture-7)
