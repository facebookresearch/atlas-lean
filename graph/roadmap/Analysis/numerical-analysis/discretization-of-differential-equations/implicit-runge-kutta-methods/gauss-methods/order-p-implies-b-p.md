# A method of order p satisfies B(p)

If an $s$-stage [Runge–Kutta method](../runge-kutta-method.md) with tableau $(A,b,c)$ has [order](order-of-a-runge-kutta-method.md) at least $p$, where $p\ge1$, then it satisfies the [simplifying condition](simplifying-conditions-b-and-c.md) $B(p)$:

$$
\sum_{j=1}^sb_jc_j^{k-1}=\frac1k\qquad(k=1,\dots,p).
$$

## Depends on

- [Order of a Runge–Kutta method](order-of-a-runge-kutta-method.md)
- [Simplifying conditions B and C](simplifying-conditions-b-and-c.md)

## Proof depends on

None.

## Sources

- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2, Remark 2.7 with (2.3)–(2.4), p. 30, for the equations $y'=(x-x_0)^{k-1}$ that show this. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>
- E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff Problems*, 2nd edition, Springer, 1993, Section II.7, on the simplifying conditions (not read; unverified).
