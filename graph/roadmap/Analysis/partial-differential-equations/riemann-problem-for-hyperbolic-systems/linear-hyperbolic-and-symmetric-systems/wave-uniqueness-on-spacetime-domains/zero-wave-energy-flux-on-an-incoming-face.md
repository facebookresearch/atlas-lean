# Zero wave-energy flux on an incoming face

**Lemma (incoming boundary step in Ivrii, §9.2.3, (9.2.5), p. 290).** Fix $c>0$. Let $u$ be a real classical solution of $u_{tt}-c^2\Delta_x u=0$ in a domain in $\mathbb R_t\times\mathbb R_x^n$, twice continuously differentiable up to a smooth boundary face $\Sigma_-$. Suppose its outward unit normal $\nu=(\nu_t,\nu_x)$ satisfies $c|\nu_x|\le -\nu_t$. If $u=u_t=0$ on $\Sigma_-$, then the outward wave-energy flux density vanishes there:

$$
\frac12\bigl(u_t^2+c^2|\nabla_x u|^2\bigr)\nu_t-c^2u_t\nabla_x u\cdot\nu_x=0.
$$

The unit normal and the incoming inequality imply $\nu_t<0$, including when $c|\nu_x|=-\nu_t$. The face is therefore locally a graph $t=f(x)$. Differentiating the zero trace $u(f(x),x)=0$ gives $\nabla_x u+u_t\nabla_x f=0$ on the graph. Since $u_t=0$ there, the spatial gradient also vanishes. Substituting both zero derivatives into the flux determined by (9.2.2) gives the claim.

## Depends on

- [Spacetime boundary types for a wave speed](spacetime-boundary-types-for-a-wave-speed.md)

## Proof depends on

- [Implicit function theorem](../../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): the nonzero time component of the normal gives the local time graph.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=301), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §9.2.1, (9.2.2), p. 289, and §9.2.3, (9.2.5) and the removal of the incoming boundary term, p. 290.
