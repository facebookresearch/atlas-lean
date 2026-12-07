# Flat-output spline reduction of kinodynamic planning

For a differentially flat system with reconstruction order $r + 1$, every smooth flat-output curve $y : [0, T] \to \mathbb{R}^m$ of class $C^{r+1}$ whose jet stays in the regular domain maps directly to an exact dynamically feasible state–control trajectory $(x(t), u(t))$, reducing two-point kinodynamic boundary-value planning to interpolation in flat-output space subject to the regular-domain condition.

Let $\dot x = f(x, u)$ be a differentially flat system on an open jet domain $\mathcal{O}_\Psi$ with flat output $y \in \mathbb{R}^m$ and smooth algebraic recovery maps $x = \Psi_x(y, \dots, y^{(r)})$ and $u = \Psi_u(y, \dots, y^{(r+1)})$. Fix a horizon $T > 0$ and endpoint flat jets $J_0 = (y_0, \dots, y_0^{(r)})$ and $J_T = (y_T, \dots, y_T^{(r)})$ whose images define boundary states $x_0 = \Psi_x(J_0)$ and $x_T = \Psi_x(J_T)$.

1. **Exact kinodynamic feasibility.** For every $C^{r+1}$ curve $y : [0, T] \to \mathbb{R}^m$ satisfying $(y(0), \dots, y^{(r)}(0)) = J_0$, $(y(T), \dots, y^{(r)}(T)) = J_T$, and $(y(t), \dots, y^{(r+1)}(t)) \in \mathcal{O}_\Psi$ for all $t \in [0, T]$, the pair $x = \Psi_x(y, \dots, y^{(r)})$, $u = \Psi_u(y, \dots, y^{(r+1)})$ is an exact dynamically feasible solution of $\dot x = f(x, u)$ on $[0, T]$ with the induced endpoint states $x(0) = x_0$ and $x(T) = x_T$.

2. **Minimal Hermite polynomial degree.** There exists a unique polynomial curve $y^\star : [0, T] \to \mathbb{R}^m$ of componentwise degree at most $2r + 1$ interpolating the $2(r + 1)$ boundary derivative conditions $J_0$ and $J_T$ (when its $(r+1)$-jet lies in $\mathcal{O}_\Psi$, it furnishes a closed-form kinodynamic steering primitive).

**Proof.** Part 1 is an immediate consequence of the differential independence property in the definition of differential flatness: because $(\Psi_x, \Psi_u)$ satisfies $\frac{d}{dt}\Psi_x(y, \dots, y^{(r)}) = f(\Psi_x, \Psi_u)$ identically on $\mathcal{O}_\Psi$, evaluating along any $C^{r+1}$ flat curve $y$ produces an exact trajectory with $x(0) = \Psi_x(J_0) = x_0$ and $x(T) = \Psi_x(J_T) = x_T$. Part 2 follows by two-point Hermite interpolation on each component of $\mathbb{R}^m$: specifying derivatives of orders $0, \dots, r$ at $t = 0$ and $t = T$ imposes $2r + 2$ linearly independent constraints on the $(2r + 2)$-dimensional space of polynomials of degree $\le 2r + 1$.

## Depends on

- [Differentially flat control systems](differentially-flat-control-systems.md)

## Proof depends on

- [Differentially flat control systems](differentially-flat-control-systems.md)

## Sources

- M. Fliess, J. Lévine, P. Martin, and P. Rouchon, *Flatness and Defect of Non-Linear Systems: Introductory Theory and Examples*, International Journal of Control 61(6) (1995), 1327–1361, [doi:10.1080/00207179508921959](https://doi.org/10.1080/00207179508921959), flat-output trajectory generation without integration.
- D. Mellinger and V. Kumar, *Minimum Snap Trajectory Generation and Control for Quadrotors*, Proceedings of the 2011 IEEE International Conference on Robotics and Automation (ICRA), 2520–2525, [doi:10.1109/ICRA.2011.5980409](https://doi.org/10.1109/ICRA.2011.5980409), polynomial flat-output trajectory generation for quadrotors.
