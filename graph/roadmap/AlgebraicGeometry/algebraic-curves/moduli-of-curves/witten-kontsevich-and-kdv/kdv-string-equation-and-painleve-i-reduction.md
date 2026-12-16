# String equation reduction of KdV to the Painlevé I equation

Restricting the Witten–Kontsevich $2$-point function $u = \hbar^2 \partial_{t_0}^2 F$ to the pure-gravity locus ($t_k = 0$ for $k \ge 3$ and $t_1 = 0$, $t_2 = c \ne 0$) reduces the string equation coupled with the KdV hierarchy to the Painlevé I ordinary differential equation.

Differentiating the string equation $\partial_{t_0} F = \frac{t_0^2}{2\hbar^2} + \sum_{k \ge 0} t_{k+1} \partial_{t_k} F$ twice with respect to $t_0$ and substituting the KdV flows $\partial_{t_k} u = \partial_{t_0} R_{k+1}[u]$ (then integrating once in $t_0$, with zero integration constant from $u|_{t=0} = 0$) yields the **quantum string equation** in terms of Gel'fand–Dikii polynomials:

$$\sum_{k \ge 0} (t_k - \delta_{k,1}) R_k[u] = 0 \quad \Longleftrightarrow \quad u = t_0 + \sum_{k \ge 1} t_k R_k[u].$$

On the slice $t_1 = 0$, $t_2 = c \ne 0$, and $t_k = 0$ for all $k \ge 3$, substituting $R_2[u] = \frac{1}{2} u^2 + \frac{\hbar^2}{12} u_{xx}$ gives

$$u = t_0 + c\left(\frac{1}{2} u^2 + \frac{\hbar^2}{12} u_{xx}\right).$$

In particular, setting $c = 1$ and shifting $u(x) = 1 + w(x)$ (with $x = t_0$) yields the **Painlevé I equation**

$$\frac{\hbar^2}{6} w''(x) + w(x)^2 = 1 - 2x,$$

which matches the standard normal form $y'' = 6 y^2 + z$ after affine rescaling of $w$ and $x$, governing the double-scaling limit of $2$-dimensional pure quantum gravity.

## Depends on

- [Gel'fand–Dikii polynomials and the formal KdV hierarchy](gelfand-dikii-polynomials-and-kdv-hierarchy.md)
- [The Witten–Kontsevich theorem](witten-kontsevich-theorem.md)
- [Equivalence of $L_{-1} Z = 0$ and $L_0 Z = 0$ with the string and dilaton equations](string-and-dilaton-as-low-virasoro-constraints.md)

## Proof depends on

- [Gel'fand–Dikii polynomials and the formal KdV hierarchy](gelfand-dikii-polynomials-and-kdv-hierarchy.md)
- [The Witten–Kontsevich theorem](witten-kontsevich-theorem.md)
- [Equivalence of $L_{-1} Z = 0$ and $L_0 Z = 0$ with the string and dilaton equations](string-and-dilaton-as-low-virasoro-constraints.md)

## Sources

- E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry 1 (1991), §2.3, eq. (2.49)–(2.53), pp. 259–261, [https://doi.org/10.4310/SDG.1990.v1.n1.a5](https://doi.org/10.4310/SDG.1990.v1.n1.a5).
- P. Di Francesco, P. Ginsparg, and J. Zinn-Justin, *2D gravity and random matrices*, Phys. Rep. 254 (1995), §4.2–§4.3, pp. 42–53, [https://doi.org/10.1016/0370-1573(94)00084-G](https://doi.org/10.1016/0370-1573(94)00084-G).
