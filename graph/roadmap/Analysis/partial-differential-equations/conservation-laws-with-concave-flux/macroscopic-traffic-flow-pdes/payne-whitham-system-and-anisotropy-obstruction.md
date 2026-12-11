# Payne–Whitham second-order traffic system and the anisotropy obstruction

In the Payne–Whitham second-order traffic model the characteristic speeds are $v \pm \sqrt{p'(\rho)}$, so part of the information always travels faster than the vehicles, contrary to the anisotropy of traffic.

Let $p \in C^1((0, \infty))$ be a pressure law with $p'(\rho) > 0$ for $\rho > 0$ (for instance an isothermal law), let $V$ be an equilibrium velocity and let $\tau^{-1} \ge 0$ and $\nu \ge 0$ be constants. The **Payne–Whitham type model** for the density $\rho > 0$ and the velocity $v$ is

$$
\partial_t \rho + \partial_x(\rho v) = 0, \qquad \partial_t v + v\, \partial_x v + \rho^{-1} p'(\rho)\, \partial_x \rho = \tau^{-1}\bigl(V(\rho) - v\bigr) + \nu\, \partial_x^2 v.
$$

When $\tau^{-1} = \nu = 0$, the characteristic speeds of this system at a state $(\rho, v)$ with $\rho > 0$ are

$$
\lambda_\pm(\rho, v) = v \pm \sqrt{p'(\rho)}.
$$

In particular $\lambda_+(\rho, v) > v$ at every such state: some of the information travels faster than the velocity $v$ of the cars.

## Remarks

The source's claims beyond the statement above. "Indeed, in numerous cases, solving the above Riemann problem will produce intermediate states $U := (\rho, v)$ with negative speed!" (Aw–Rascle, Section 1); the appendix of the same paper compares Riemann solutions of this model with those of the Aw–Rascle model ("Negative velocities appear with the PW model", caption of Figure 5.2).

## Sources

- [A. Aw and M. Rascle, Resurrection of "second order" models of traffic flow, *SIAM J. Appl. Math.* 60 (2000), 916–938](https://doi.org/10.1137/S0036139997332099), Section 1, eqs. (1.2)–(1.5), and Appendix.
- [C. F. Daganzo, Requiem for second-order fluid approximations of traffic flow, *Transp. Res. Part B* 29 (1995), 279–286](https://doi.org/10.1016/0191-2615(95)00007-Z) (the critique of such models that Aw–Rascle, Section 1, take up).
