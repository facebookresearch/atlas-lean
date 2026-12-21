# Genus-$0$ string equation and the dispersionless KdV (Burgers) hierarchy

In genus $0$, the $2$-point function $u_0 = \partial_{t_0}^2 F_0$ is the unique formal power series solution of the implicit string equation $u_0 = t_0 + \sum_{k \ge 1} t_k \frac{u_0^k}{k!}$ and solves the dispersionless KdV (Riemann–Hopf) hierarchy $\partial_{t_k} u_0 = \frac{u_0^k}{k!} \partial_{t_0} u_0$.

Using the genus-$0$ closed formula $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_0 = \frac{(n - 3)!}{d_1! \cdots d_n!}$ for $\sum d_i = n - 3$, differentiating $F_0$ twice with respect to $t_0$ gives

$$u_0(t_0, t_1, \dots) = \frac{\partial^2 F_0}{\partial t_0^2} = \sum_{m \ge 1} \frac{1}{m!} \sum_{d_1 + \dots + d_m = m - 1} \frac{(m - 1)!}{d_1! \cdots d_m!} t_{d_1} \cdots t_{d_m} = t_0 + t_0 t_1 + \frac{1}{2} t_0^2 t_2 + \cdots.$$

By Lagrange inversion (or by differentiating the genus-$0$ string equation $\partial_{t_0} F_0 = \frac{t_0^2}{2} + \sum_{k \ge 0} t_{k+1} \partial_{t_k} F_0$ twice in $t_0$ and using the genus-$0$ topological recursion relation $\partial_{t_k} \partial_{t_0}^2 F_0 = (\partial_{t_{k-1}} \partial_{t_0} F_0) (\partial_{t_0}^3 F_0)$), $u_0$ satisfies:

1. **Genus-$0$ string equation**:

$$u_0 = t_0 + \sum_{k \ge 1} t_k \frac{u_0^k}{k!};$$

2. **Dispersionless KdV hierarchy**: for every integer $k \ge 0$,

$$\frac{\partial u_0}{\partial t_k} = \frac{u_0^k}{k!} \frac{\partial u_0}{\partial t_0}.$$

Setting $t_k = 0$ for all $k \ge 2$ gives $u_0 = t_0 / (1 - t_1)$, which directly recovers $\langle \tau_1^m \tau_0^3 \rangle_0 = m!$.

## Depends on

- [Witten's free energy $F(t_0, t_1, \dots)$ and partition function $Z_{\mathrm{WK}}$](witten-free-energy-and-tau-function.md)

## Proof depends on

- [Closed formula for genus-$0$ $\psi$-class intersection numbers](genus-zero-descendant-closed-formula.md)
- [Witten's free energy $F(t_0, t_1, \dots)$ and partition function $Z_{\mathrm{WK}}$](witten-free-energy-and-tau-function.md)

## Sources

- E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry 1 (1991), §2, eq. (2.29)–(2.34), pp. 252–255, [https://doi.org/10.4310/SDG.1990.v1.n1.a5](https://doi.org/10.4310/SDG.1990.v1.n1.a5).
- B. Dubrovin, *Geometry of 2D topological field theories*, in *Integrable Systems and Quantum Groups*, Lecture Notes in Mathematics 1620, Springer, 1996, Lecture 1, pp. 131–136, [https://doi.org/10.1007/BFb0094793](https://doi.org/10.1007/BFb0094793).
