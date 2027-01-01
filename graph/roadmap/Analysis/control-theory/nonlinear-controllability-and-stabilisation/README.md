# Nonlinear controllability and stabilisation

For a nonlinear control system $\dot x = f(x, u)$ with state $x \in \mathbb{R}^n$, control $u \in \mathbb{R}^m$, $f$ smooth and $f(0, 0) = 0$, the first question is small-time local controllability at the equilibrium. If the linearised system $\dot y = \partial_x f(0,0) \, y + \partial_u f(0,0) \, v$ is controllable, so is the nonlinear one (the linear test, Coron, *Control and Nonlinearity*, AMS 2007, Theorem 3.8). When the linear test fails, iterated Lie brackets of the vector fields take over. For a driftless control-affine system $\dot x = \sum_i u_i f_i(x)$ with smooth vector fields $f_i$ on $\mathbb{R}^n$ the **Lie algebra rank condition** — the values at $x$ of the fields and their iterated brackets span the state space — is sufficient for controllability: this is the **Rashevskii–Chow theorem** (Rashevskii 1938, Chow 1939; Coron, Theorems 3.18 and 3.19). For analytic systems it is also necessary for small-time local controllability (Hermann–Nagano, Coron Theorem 3.17).

Controllability does not give stabilisability by continuous stationary feedback. **Brockett's condition** (Brockett 1983; Coron, Theorem 11.1) is necessary for it: the image under $f$ of every neighbourhood of $(0, 0)$ must be a neighbourhood of $0$. The nonholonomic integrator $\dot x_1 = u_1$, $\dot x_2 = u_2$, $\dot x_3 = x_1 u_2 - x_2 u_1$ satisfies the Lie algebra rank condition, hence is small-time locally controllable, but violates Brockett's condition (Coron, Example 11.2). Stronger necessary conditions are the index condition of Krasnosel'skiĭ and Zabczyk (Coron, Theorem 11.4) and Coron's condition on stable homotopy groups (Coron 1990; Coron, Theorem 11.6). The obstruction disappears with time-varying feedback: every driftless system satisfying the Lie algebra rank condition on $\mathbb{R}^n \setminus \{0\}$ is globally asymptotically stabilisable by smooth periodic time-varying feedback laws (Coron 1992, Coron Theorem 11.14).

**The return method.** Coron introduced the return method in "Global asymptotic stabilization for controllable systems without drift" (*Math. Control Signals Systems* 5 (1992), 295–312) for that stabilisation problem, and first used it for the controllability of a partial differential equation in "Contrôlabilité exacte frontière de l'équation d'Euler des fluides parfaits incompressibles bidimensionnels" (*C. R. Acad. Sci. Paris Sér. I* 317 (1993), 271–276) and "On the controllability of 2-D incompressible perfect fluids" (*J. Math. Pures Appl.* 75 (1996), 155–188). The idea (Coron, *Control and Nonlinearity*, Chapter 6): to prove local controllability at an equilibrium $(0, 0)$ when the linearised system there is not controllable, look for a trajectory $(\bar x, \bar u)$ on $[0, T]$ that starts and ends at the equilibrium, $\bar x(0) = \bar x(T) = 0$, with $\bar u$ small, along which the linearised (time-varying) system is controllable. Local controllability along that trajectory (Coron, Theorem 3.6) then gives $\eta > 0$ such that every state within $\eta$ of $0$ can be steered in time $T$ to every other such state by a control close to $\bar u$; since $T$ and $\lVert \bar u \rVert_\infty$ can be taken arbitrarily small, the system is small-time locally controllable. Iterated Lie brackets are of little use for many partial differential equations, while linear partial differential equations have powerful controllability methods (Chapter 2), and the return method reduces nonlinear controllability to those. It has given controllability results for the Euler and Navier–Stokes equations of incompressible fluids, the Burgers equation, the shallow water equations and a Schrödinger equation (Coron, Chapters 6 and 9), often combined with quasi-static deformations (Chapter 7) and power series expansions (Chapter 8).

The pages below give the definitions, the Lie algebra rank condition and the failure of Brockett's condition for the nonholonomic integrator, the Rashevskii–Chow theorem and Brockett's theorem. The linear test, the Hermann–Nagano theorem, time-varying feedback and the return method itself lie beyond them.

- [Iterated Lie brackets of a family of vector fields](iterated-lie-brackets.md)
- [Accessibility space of a driftless system at a point](accessibility-space.md)
- [Rashevskii–Chow theorem](rashevskii-chow.md)
- [Local asymptotic stability of the origin for a vector field](is-locally-asymptotically-stable.md)
- [Stabilisability by continuous stationary feedback](is-locally-asymptotically-stabilizable.md)
- [Brockett's condition](brockett-condition.md)
- [Brockett's necessary condition for stabilisation](brockett-condition-of-is-locally-asympto.md)
- [The nonholonomic integrator](nonholonomic-integrator.md)
- [Vector fields of the nonholonomic integrator](nonholonomic-fields.md)
- [The nonholonomic integrator as a driftless system](nonholonomic-integrator-eq-sum.md)
- [The bracket of the nonholonomic integrator](lie-bracket-nonholonomic-fields.md)
- [The nonholonomic integrator satisfies the Lie algebra rank condition](accessibility-space-nonholonomic-fields.md)
- [The nonholonomic integrator violates Brockett's condition](not-brockett-condition-nonholonomic-inte.md)
- [Control barrier functions keep the safe set forward invariant](control-barrier-functions-keep-the-safe-set-forward-invariant.md)
- [The unicycle satisfies the Lie algebra rank condition and is controllable](the-unicycle-satisfies-the-lie-algebra-rank-condition-and-is-controllable.md)
- [Commutator of Lie derivatives](commutator-of-lie-derivatives.md)
- [Triangular recursion for iterated Lie derivatives](triangular-recursion-for-iterated-lie-derivatives.md)
- [Boundary and interior vanishing in the Lie triangle](boundary-and-interior-vanishing-in-the-lie-triangle.md)
- [Nonvanishing mixed Lie derivatives](nonvanishing-mixed-lie-derivatives.md)
- [Independence from mixed Lie derivatives](independence-from-mixed-lie-derivatives.md)
- [Lie-derivative characterization of controller coordinates](lie-derivative-characterization-of-controller-coordinates.md)
- [Feedback linearization of single-input systems](feedback-linearization-of-single-input-systems.md)
- [Kinematics, turning radius and controllability of a car-like robot](kinematics-turning-radius-and-controllability-of-a-car-like-robot.md)
- [The endpoint map of a control system is differentiable, with the linearization as derivative](the-endpoint-map-of-a-control-system-is-differentiable-with-the-linearization-as-derivative.md)

## Related topics

- [Controllability of linear systems](../controllability-of-linear-systems/README.md): the Kalman rank condition is the linear case of the Lie algebra rank condition, and the basis of the linear test and of the return method.
- [Pole placement](../pole-placement/README.md): stabilisation of controllable linear systems, and through linearisation of nonlinear systems with controllable linearisation.
- [LaSalle's invariance principle](../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/README.md): the standard tool to prove asymptotic stability of closed-loop systems from a Lyapunov function whose derivative is only nonpositive; Coron uses it for feedback design (Sections 12.2 and 13.1).
- [Lyapunov's indirect method](../../ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-indirect-method/README.md): local asymptotic stability from the linearisation, as used for linear feedback of nonlinear systems.
- [Maximal solutions and global existence](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/README.md) and [Cauchy–Peano existence theorem](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/cauchy-peano-exists.md): a continuous feedback gives a closed loop with solutions that need not be unique, which is why stability is imposed on every solution.
- [Picard iteration](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/README.md): for a Lipschitz closed-loop vector field, solutions are unique and given by successive approximation; continuous feedback laws only guarantee existence.
- [Viscosity solutions of Hamilton–Jacobi equations](../../partial-differential-equations/viscosity-solutions-of-hamilton-jacobi-equations/README.md): value functions of nonlinear optimal control problems solve Hamilton–Jacobi–Bellman equations in the viscosity sense.

- [Controllable set](is-controllable-set.md)

- [Trajectory under a piecewise-constant input](is-piecewise-constant-trajectory.md)

- [Trajectory points are reachable](mem-reachable-set.md)

- [Switching times of a piecewise-constant input](is-switching-sequence.md)

- [Forward orbit under an autonomous vector field](forward-orbit.md)

- [Reachable set of a family of vector fields](reachable-set.md)

- [Stable set of a point](stable-set.md)

- [Unstable set of a point](unstable-set.md)
