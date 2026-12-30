# The order of an s-stage Runge–Kutta method is at most 2s

Let $s\ge1$. If an $s$-stage [Runge–Kutta method](../runge-kutta-method.md) has [order](order-of-a-runge-kutta-method.md) at least $p$, then $p\le2s$.

## Depends on

- [Order of a Runge–Kutta method](order-of-a-runge-kutta-method.md)

## Proof depends on

- [A method of order p satisfies B(p)](order-p-implies-b-p.md), used for $p=2s+1$.
- [Simplifying conditions B and C](simplifying-conditions-b-and-c.md): the form of $B(2s+1)$ for polynomials of degree at most $2s$, which holds for nodes outside $[0,1]$ too.

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2, the remarks after Theorem 3.8, p. 37, which state the bound without proof, and Section 3.2.2, p. 39. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2, Example 2.8, p. 30, where $2s$ is called the maximal possible order. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>
