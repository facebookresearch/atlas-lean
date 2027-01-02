# Primer equation on thrust and coast arcs of a normal extremal

Consider a normal extremal of the [fixed-endpoint minimum-fuel transfer](fixed-endpoint-minimum-fuel-transfer.md)
with position $r$, velocity $v$ and mass $m$ on $[0,t_f]$, where $t_f$ is the transfer time.
This is an admissible transfer that satisfies the conditions of the
[maximum principle](../../../../Physics/classical-mechanics/flight-and-spaceflight/convex-trajectory-optimization-and-guidance/pontryagin-maximum-principle-for-fixed-time-optimal-control.md) with $\lambda_0=-1$.
The state is $(r,v,m)$, the control is the thrust magnitude $T$ with the unit direction $u$,
and the cost is $-m(t_f)$. There is no multiplier for the dry-mass bound $m\ge m_{\mathrm{dry}}$.

Use the Pontryagin maximum convention
and let $\lambda_r,\lambda_v,\lambda_m$ be the corresponding costates. The
[primer vector](transfer-hamiltonian.md) is $p=\lambda_v$.

For a smooth gravity field $g(r)$ with Jacobian $G(r)=\partial g/\partial r$,
the primer is twice continuously differentiable on $[0,t_f]$. At every time, on
thrusting arcs, on coast arcs and across switches, it satisfies

$$
\ddot p=G(r)^{\mathsf T}p.
$$

For $g$ the [gradient](../../../real-functions/multivariable-calculus/gradient/gradient-of-a-scalar-function.md) of a potential the equation reads $\ddot p=G(r)p$.

The control conditions hold at almost every time.
On a thrusting arc ($T>0$) with $p\ne 0$, the direction is $u=p/\|p\|$. On a coast
arc ($T=0$), the direction affects neither the dynamics nor the Hamiltonian, and any unit
direction is optimal. With exhaust speed $c$ and maximum thrust $T_{\max}$, the
[pointwise thrust rule](maximizing-bounded-thrust.md) prescribes $T=T_{\max}$
where the [switching function](primer-switching-function.md) $S=\|p\|/m-\lambda_m/c$ is
positive and $T=0$ where it is negative. It leaves $T$ open where $S=0$. Whether
these conditions suffice for an optimal transfer is not part of this page.

## Depends on

- [Fixed-endpoint minimum-fuel transfer](fixed-endpoint-minimum-fuel-transfer.md)
- [Bounded-thrust dynamics at constant exhaust speed](bounded-thrust-dynamics.md)
- [Pontryagin maximum principle for fixed-time optimal control](../../../../Physics/classical-mechanics/flight-and-spaceflight/convex-trajectory-optimization-and-guidance/pontryagin-maximum-principle-for-fixed-time-optimal-control.md)
- [Hamiltonian and primer vector for a variable-mass transfer](transfer-hamiltonian.md)
- [Switching function for a variable-mass transfer](primer-switching-function.md)
- [Jacobian matrix](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Gradient of a scalar function](../../../real-functions/multivariable-calculus/gradient/gradient-of-a-scalar-function.md)

## Proof depends on

- [Pointwise thrust selection by Hamiltonian maximization](maximizing-bounded-thrust.md)
- [Absolute continuity implies continuity on the interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolute-continuity-implies-continuity.md): the position and the costates.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the adjoint equations in integral form, coordinate by coordinate.
- [Derivative of an interval integral at the upper endpoint](../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): the adjoint equations at every time.
- [Hessian matrix](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Symmetry of the Hessian](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix-symmetric.md)

## Related results

- [Velocity adjoint on a coast arc](velocity-adjoint-on-a-coast.md): the coast case for a symmetric Jacobian, in a minimum convention where the primer is $-\lambda_v$.

## Sources

- D. F. Lawden, *Optimal Trajectories for Space Navigation*, Butterworths, 1963 (not read; unverified).
- J. E. Prussing and B. A. Conway, *Orbital Mechanics*, 2nd edition, Oxford University Press, 2013, for primer-vector theory (not read; unverified).
- J. M. Longuski, J. J. Guzman and J. E. Prussing, [*Optimal Control with Aerospace Applications*](https://prussing.ae.illinois.edu/ae508/lgp_chapter10.pdf), Microcosm Press and Springer, 2014, author's chapter 10 PDF, §10.5.1, pp. 193–196, (10.25)–(10.33) and (10.40)–(10.44), for the symmetric gravity gradient and primer direction and equation. This treatment tracks mass separately and uses $p=-\lambda_v$ in the minimum convention.
- J. J. Guzmán, L. M. Mailhe, C. Schiff, S. P. Hughes and D. C. Folta, [*Primer Vector Optimization: Survey of Theory, New Analysis and Applications*](https://ntrs.nasa.gov/api/citations/20030032208/downloads/20030032208.pdf), 53rd International Astronautical Congress, 2002, IAC-02-A.6.09, pp. 2–4, (8)–(9), (12)–(16), the identification of $p$ before (18), and (26)–(27): thrust bound, variable-mass Hamiltonian in the maximum convention and coast adjoint.
- L. Mascolo and L. Casalino, [*Optimal Escape from Sun-Earth and Earth-Moon L2 with Electric Propulsion*](https://iris.polito.it/retrieve/handle/11583/2960420/575291), Aerospace 9 (2022), article 186, §3, p. 5, first paragraph, for the variable-mass Hamiltonian, velocity costate and pointwise direction and switching rule in the escape problem.
