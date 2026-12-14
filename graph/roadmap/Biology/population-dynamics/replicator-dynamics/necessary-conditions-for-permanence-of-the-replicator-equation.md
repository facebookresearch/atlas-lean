# Necessary conditions for permanence of the replicator equation

Let $A$ be a real $n \times n$ matrix and consider the replicator equation $\dot x_i = x_i\bigl((Ax)_i - x \cdot Ax\bigr)$ on the simplex $S_n$, whose [solutions](is-solution.md) and [rest points](is-rest-point.md) are those of the replicator equation with fitness $x \mapsto Ax$. If the replicator equation is [permanent](permanence-of-the-replicator-equation.md), then it has a unique rest point $z$ in the interior of $S_n$, and the time averages along each interior orbit converge to $z$:

$$\frac1T\int_0^T x_i(t)\,dt \longrightarrow z_i \qquad (T \to \infty,\ i = 1, \dots, n).$$

If moreover $a_{ii} = 0$ for every $i$, then $(-1)^{n-1}\det A > 0$ and $z^{\mathsf T}Az > 0$.

## Remarks

The source's claims beyond the statement above. After Theorem 4: "Conversely, if the replicator equation (3) has no rest point in $\operatorname{int} S_n$, then every orbit converges to the boundary of $S_n$."

## Depends on

- [Permanence of the replicator equation](permanence-of-the-replicator-equation.md)
- [Rest point of the replicator equation](is-rest-point.md)

## Proof depends on

None.

## Sources

- J. Hofbauer and K. Sigmund, Evolutionary game dynamics, Bull. Amer. Math. Soc. 40 (2003), 479–519, <https://doi.org/10.1090/S0273-0979-03-00988-1>, Section 2.5, Theorem 4 (citing Hofbauer and Sigmund 1988).
