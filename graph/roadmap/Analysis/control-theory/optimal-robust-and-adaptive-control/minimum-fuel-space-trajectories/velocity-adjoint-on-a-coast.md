# Velocity adjoint on a coast arc

Consider a coast arc ($T=0$) of an optimal transfer at constant exhaust speed.
Use the minimum convention of Longuski, Guzman and Prussing: the state is position
and velocity $r,v\in\mathbb R^3$, mass is tracked separately, and the cost is the
integral of the thrust acceleration magnitude $\Gamma=T/m$ over the transfer, where
$m>0$ is the spacecraft mass.

Let $G(r)$ be the Jacobian of the gravitational acceleration $g(r)$ and assume
$G(r)$ is symmetric. Let $\lambda_r,\lambda_v\in\mathbb R^3$ be the position and
velocity costates satisfying

$$
\dot\lambda_r^{\mathsf T}=-\lambda_v^{\mathsf T}G(r),\qquad
\dot\lambda_v^{\mathsf T}=-\lambda_r^{\mathsf T}.
$$

In this convention the primer is $p=-\lambda_v$. It satisfies

$$
\dot p=\lambda_r,\qquad \ddot p=G(r)p.
$$

## Depends on

- [Bounded-thrust dynamics at constant exhaust speed](bounded-thrust-dynamics.md)
- [Jacobian matrix](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)

## Sources

- J. M. Longuski, J. J. Guzman and J. E. Prussing, [*Optimal Control with Aerospace Applications*](https://prussing.ae.illinois.edu/ae508/lgp_chapter10.pdf), Microcosm Press and Springer, 2014, author's chapter 10 PDF, §10.5.1, pp. 193–197, (10.25)–(10.33), (10.40), (10.43)–(10.44) and (10.49), for the cost, state, adjoint equations, primer convention and coast case; p. 201, Example 10.2, solution 1, for the primer equation on a null-thrust arc.
- J. J. Guzmán, L. M. Mailhe, C. Schiff, S. P. Hughes and D. C. Folta, [*Primer Vector Optimization: Survey of Theory, New Analysis and Applications*](https://ntrs.nasa.gov/api/citations/20030032208/downloads/20030032208.pdf), 53rd International Astronautical Congress, 2002, IAC-02-A.6.09, p. 2, (1)–(4), and p. 4, (22)–(27), for comparison with the linearized coast system.
