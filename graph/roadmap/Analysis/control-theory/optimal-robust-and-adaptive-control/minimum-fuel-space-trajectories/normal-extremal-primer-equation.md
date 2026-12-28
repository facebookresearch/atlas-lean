# Primer equation on thrust and coast arcs of a normal extremal

Consider a normal extremal of the [fixed-endpoint minimum-fuel transfer](fixed-endpoint-minimum-fuel-transfer.md)
with position $r$, velocity $v$ and mass $m$. Use the Pontryagin maximum convention
and let $\lambda_r,\lambda_v,\lambda_m$ be the corresponding costates. The
[primer vector](transfer-hamiltonian.md) is $p=\lambda_v$.

For a smooth gravity field $g(r)$ with Jacobian $G(r)=\partial g/\partial r$,
the target equation for the primer on both thrusting and coasting arcs is

$$
\ddot p=G(r)^{\mathsf T}p.
$$

For $g$ the gradient of a potential the equation reads $\ddot p=G(r)p$.

The control conditions concern the thrust magnitude $T$ and unit direction $u$.
On a thrusting arc ($T>0$) with $p\ne 0$, the direction is $u=p/\|p\|$. On a coast
arc ($T=0$), the direction does not affect the dynamics and any unit direction is
optimal. With exhaust speed $c$ and maximum thrust $T_{\max}$, the
[pointwise thrust rule](maximizing-bounded-thrust.md) prescribes $T=T_{\max}$
where the switching function $S=\|p\|/m-\lambda_m/c$ is positive and $T=0$ where
it is negative.

## Depends on

- [Fixed-endpoint minimum-fuel transfer](fixed-endpoint-minimum-fuel-transfer.md)
- [Bounded-thrust dynamics at constant exhaust speed](bounded-thrust-dynamics.md)
- [Pontryagin maximum principle for fixed-time optimal control](../../../../Physics/classical-mechanics/flight-and-spaceflight/convex-trajectory-optimization-and-guidance/pontryagin-maximum-principle-for-fixed-time-optimal-control.md)
- [Hamiltonian and primer vector for a variable-mass transfer](transfer-hamiltonian.md)
- [Switching function for a variable-mass transfer](primer-switching-function.md)
- [Jacobian matrix](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)

## Proof depends on

- [Pointwise thrust selection by Hamiltonian maximization](maximizing-bounded-thrust.md)
- [Velocity adjoint on a coast arc](velocity-adjoint-on-a-coast.md)
- [Hessian matrix](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Symmetry of the Hessian](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix-symmetric.md)

## Expansion

Assume an optimum with normal multipliers. Justify the fixed-time maximum principle
on the positive-mass domain under the fuel budget. Specify when the pointwise
control conditions hold and account for the freedom in direction at zero thrust.

Establish the transposed-Jacobian equation without assuming symmetry, retaining
mass as a state on thrusting arcs, on coast arcs and across switches. Distinguish
this maximum convention from the minimum convention in the coast calculation.
Treat singular arcs ($S\equiv 0$) and sufficiency separately.

## Sources

- D. F. Lawden, *Optimal Trajectories for Space Navigation*, Butterworths, 1963 (not read; unverified).
- J. E. Prussing and B. A. Conway, *Orbital Mechanics*, 2nd edition, Oxford University Press, 2013, for primer-vector theory (not read; unverified).
- J. M. Longuski, J. J. Guzman and J. E. Prussing, [*Optimal Control with Aerospace Applications*](https://prussing.ae.illinois.edu/ae508/lgp_chapter10.pdf), Microcosm Press and Springer, 2014, author's chapter 10 PDF, §10.5.1, pp. 193–196, (10.25)–(10.33) and (10.40)–(10.44), for the symmetric gravity gradient and primer direction and equation. This treatment tracks mass separately and uses $p=-\lambda_v$ in the minimum convention.
- J. J. Guzmán, L. M. Mailhe, C. Schiff, S. P. Hughes and D. C. Folta, [*Primer Vector Optimization: Survey of Theory, New Analysis and Applications*](https://ntrs.nasa.gov/api/citations/20030032208/downloads/20030032208.pdf), 53rd International Astronautical Congress, 2002, IAC-02-A.6.09, pp. 2–4, (8)–(9), (12)–(16), the identification of $p$ before (18), and (26)–(27): thrust bound, variable-mass Hamiltonian in the maximum convention and coast adjoint.
- L. Mascolo and L. Casalino, [*Optimal Escape from Sun-Earth and Earth-Moon L2 with Electric Propulsion*](https://iris.polito.it/retrieve/handle/11583/2960420/575291), Aerospace 9 (2022), article 186, §3, p. 5, first paragraph, for the variable-mass Hamiltonian, velocity costate and pointwise direction and switching rule in the escape problem.
