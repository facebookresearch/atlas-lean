# Order of a Runge–Kutta method

Let $(A,b,c)$ be the tableau of an $s$-stage [Runge–Kutta method](../runge-kutta-method.md) and let $p\ge0$ be an integer. The method has *order at least $p$* if the following holds for every $d\ge1$, every infinitely differentiable $f:\mathbb R\times\mathbb R^d\to\mathbb R^d$ and every $(t_0,y_0)\in\mathbb R\times\mathbb R^d$.

Let $y$ be the solution of $y'=f(t,y)$, $y(t_0)=y_0$, near $t_0$. Let $h_0>0$ and let $g_1,\dots,g_s:(0,h_0)\to\mathbb R^d$ be functions such that $(g_1(h),\dots,g_s(h))$ solves the stage equations for the step $h$ and $g_i(h)\to y_0$ as $h\to0$. Then the steps $y_1(h)=y_0+h\sum_ib_if(t_0+c_ih,g_i(h))$ satisfy

$$
y_1(h)-y(t_0+h)=O(h^{p+1})\qquad(h\to0).
$$

The method has *order $p$* if it has order at least $p$ but not order at least $p+1$.

Functions $g_i$ of this kind always exist, and any two choices agree for small $h$; see [stage solutions near the initial state](stage-solutions-near-the-initial-state.md). So the definition speaks of one well-defined step for each small $h$.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../runge-kutta-method.md)
- [Picard–Lindelöf theorem with an explicit existence interval](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md): the solution $y$ near $t_0$.

## Proof depends on

- [Stage solutions near the initial state](stage-solutions-near-the-initial-state.md): the functions $g_i$ exist, and any two choices agree for small $h$.

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Section 3.2, the remarks after Theorem 3.8, p. 37, which carry the notion of order over from explicit to implicit methods. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
- E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff Problems*, 2nd edition, Springer, 1993, Section II.1, the definition of the order (not read; unverified).
