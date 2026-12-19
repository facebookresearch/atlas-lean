# An s-stage Runge–Kutta method has order at most 2s

Let $s \ge 1$. No $s$-stage [Runge–Kutta method](../runge-kutta-method.md), whatever its real tableau $(A, b, c)$, has [order at least $2s + 1$](order-of-a-runge-kutta-method.md). Hence the order of an $s$-stage method, when it is defined, is at most $2s$.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../runge-kutta-method.md)
- [Order of a Runge–Kutta method](order-of-a-runge-kutta-method.md)

## Proof depends on

- [Simplifying conditions B(p), C(l) and D(m)](simplifying-conditions.md): the condition $B(p)$ and its reading as exactness of a quadrature rule.

## Related topics

- [Order 2s of the Gauss methods](order-of-the-gauss-methods.md): the bound is attained.

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2, p. 37 (the order of an $s$-stage implicit method can exceed $s$ but not $2s$) and Section 3.2.2, p. 39 (the order $2s$ of the Gauss methods is optimal). <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2, Example 2.8, p. 30: $2s$ is the maximal possible order of a method with $s$ stages. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>
