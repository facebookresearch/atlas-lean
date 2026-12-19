# Simplifying conditions B(p), C(l) and D(m)

Let $(A, b, c)$ be the tableau of an $s$-stage [Runge–Kutta method](../runge-kutta-method.md) and let $p, l, m \ge 0$ be integers. With the convention $0^0 = 1$, the tableau satisfies

- $B(p)$ if $\displaystyle\sum_{i=1}^{s} b_i\, c_i^{k-1} = \frac1k$ for $k = 1, \dots, p$;
- $C(l)$ if $\displaystyle\sum_{j=1}^{s} a_{ij}\, c_j^{k-1} = \frac{c_i^k}{k}$ for $i = 1, \dots, s$ and $k = 1, \dots, l$;
- $D(m)$ if $\displaystyle\sum_{i=1}^{s} b_i\, c_i^{k-1} a_{ij} = \frac{b_j\,(1 - c_j^k)}{k}$ for $j = 1, \dots, s$ and $k = 1, \dots, m$.

Every tableau satisfies $B(0)$, $C(0)$ and $D(0)$, and each condition implies the same condition with any smaller index. $B(p)$ holds exactly when the quadrature rule $\int_0^1 \varphi(x)\, dx \approx \sum_i b_i\, \varphi(c_i)$ integrates every real polynomial $\varphi$ of degree at most $p - 1$ exactly; $B(1)$ is the consistency condition $\sum_i b_i = 1$, and $C(1)$ says that each node is the corresponding row sum, $c_i = \sum_j a_{ij}$.

## Remarks

The source's claims beyond the statement above. John states, without proof, that for large enough $l$ and $m$ the conditions $C(l)$ and $D(m)$ reduce the order conditions of a Runge–Kutta method to $B(p)$ for a suitable $p$ (Remark 2.6, p. 30), and attributes the conditions to Butcher (1964).

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../runge-kutta-method.md)

## Proof depends on

None.

## Sources

- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2: Remark 2.6, pp. 29–30 (the conditions $B(p)$, $C(l)$, $D(m)$, (2.2), with $0^0 = 1$), and Remark 2.7, p. 30 ($B(p)$ as exactness of the underlying quadrature rule for polynomials of degree $p - 1$, and $C(1)$ as the row-sum condition (2.5)). <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>
- J. C. Butcher, Implicit Runge–Kutta processes, *Mathematics of Computation* 18 (1964) 50–64, introduction of the simplifying conditions, as credited by John (not read; unverified).
