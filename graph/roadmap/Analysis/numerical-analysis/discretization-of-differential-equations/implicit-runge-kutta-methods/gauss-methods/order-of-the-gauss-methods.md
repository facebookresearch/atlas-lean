# Order 2s of the Gauss methods

For every $s \ge 1$ the [$s$-stage Gauss method](gauss-legendre-runge-kutta-method.md) has [order at least $2s$](order-of-a-runge-kutta-method.md): for every $d \ge 1$, every infinitely differentiable field $f : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}^d$ that is Lipschitz continuous in the state, every $t_0$ and every $y_0$, the local error satisfies $\|y(t_0 + h) - y_1(h)\|_\infty \le C h^{2s+1}$ for $0 \le h \le H$, with constants $C \ge 0$ and $H > 0$ depending on $f$, $t_0$ and $y_0$. Since no $s$-stage method has [order at least $2s + 1$](runge-kutta-order-at-most-twice-the-stages.md), the order of the $s$-stage Gauss method is exactly $2s$. In particular the implicit midpoint rule ($s = 1$) has order $2$ and the two-stage Gauss method has order $4$.

## Expansion

A good expansion adds a page for the theorem by which the simplifying conditions reduce the order conditions of a Runge–Kutta method, in a precise form and following a source that states and proves it; John states it without proof, in the form that for large enough $l$ and $m$ the conditions $C(l)$ and $D(m)$ reduce the order conditions to $B(p)$ for a suitable $p$ (Remark 2.6, p. 30). This page then follows from that theorem and the [simplifying conditions of the Gauss methods](gauss-methods-satisfy-the-simplifying-conditions.md). Another route, also to be taken from a source that proves it, goes through the collocation characterization of the Gauss methods: the collocation polynomial through the stage values exists and gives exactly the Runge–Kutta method of the [definition](gauss-legendre-runge-kutta-method.md).

## Depends on

- [Gauss–Legendre Runge–Kutta method](gauss-legendre-runge-kutta-method.md)
- [Order of a Runge–Kutta method](order-of-a-runge-kutta-method.md)
- [An s-stage Runge–Kutta method has order at most 2s](runge-kutta-order-at-most-twice-the-stages.md)

## Proof depends on

- [The Gauss methods satisfy B(2s), C(s) and D(s)](gauss-methods-satisfy-the-simplifying-conditions.md)
- The reduction of the order conditions by the simplifying conditions, which John states without proof (Remark 2.6).

## Related topics

- [A-stability of the Gauss methods](gauss-methods-are-a-stable.md)
- [Runge–Kutta methods preserving quadratic invariants](../../geometric-numerical-integration/runge-kutta-methods-preserving-quadratic-invariants.md): a further property of the Gauss methods.

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2.2, p. 39, "Gauss methods" (the $s$-stage Gauss methods have the optimal order $2s$) and Section 3.2, p. 37 (the implicit midpoint rule has order $2$). <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
- V. John, lecture notes for the course *Numerical Mathematics 2*, Freie Universität Berlin, winter semester 2024/25, Chapter 2, "Numerical Methods for Stiff Ordinary Differential Equations", Section 2.2, Example 2.8, pp. 30–31: a Gauss–Legendre scheme with $s$ stages has the maximal possible order $2s$, obtained by showing $B(2s)$, $C(s)$ and $D(s)$. <https://www.wias-berlin.de/people/john/LEHRE/NUMERIK_II_24_25/ode_2.pdf>
- E. Süli, *B6.1 Numerical Solution of Differential Equations I: Initial-value problems*, lecture notes, Mathematical Institute, University of Oxford, version of 25 February 2022, Section 6, p. 60: the one- and two-stage Gauss–Legendre methods have orders two and four. <https://people.maths.ox.ac.uk/suli/nsde.pdf>
