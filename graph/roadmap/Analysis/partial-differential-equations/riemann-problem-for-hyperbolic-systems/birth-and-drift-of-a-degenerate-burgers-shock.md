# Birth and drift of a degenerate Burgers shock

For the periodic entropy solution of $u_t+(u^2/2)_x=0$, let the initial velocity $f$ be real and smooth with period $L>0$. Suppose $f'$ attains its strictly negative global minimum $-1/T$ at exactly one label $y_0$ modulo $L$. Assume that minimum has finite order $2m$, $m\ge1$. In a real lift write

$$ f(y_0+h)=f_0-h/T+A h^{2m+1}+B h^{2m+2}+O(h^{2m+3}),\qquad A>0,\quad f_0=f(y_0).$$

Let $F$ be a primitive of $f$. There is $\tau_0>0$ such that for $T<t<T+\tau_0$ the solution has exactly one shock per period. Lift its position $X(t)$ near $y_0+Tf_0$, put $\tau=t-T$, and define

$$s=\left(\frac{\tau}{tTA}\right)^{1/(2m)}.$$

The function $y\mapsto F(y)+(X(t)-y)^2/(2t)$ attains its minimum over $\mathbb{R}$ at exactly two labels $y_-<y_+$, both near $y_0$, and

$$ y_\pm=y_0+s\left(\mathord{\pm}1-\frac{(m+1)B}{m(2m+3)A}s+O(s^2)\right).$$

The position and the jump size $J=u(X(t)-,t)-u(X(t)+,t)$ satisfy

$$X(t)=y_0+t f_0+\frac{\tau s^2}{T}\frac{B}{(2m+3)A}+O(\tau s^3),\qquad J(t)=\frac{2s}{t}\big(1+O(s^2)\big).$$

The constants in the $O$-terms depend only on $f$, and the bounds hold for all $t$ in $(T,T+\tau_0)$.

## Depends on

- [Kružkov entropy solution](scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md): the notion of solution used.
- [Lax entropy condition for scalar conservation laws](scalar-conservation-laws-and-entropy-solutions/lax-entropy-condition-for-scalar-shocks.md): the shocks counted are the jumps of that solution, which are Lax-admissible.

## Proof depends on

- [The Hopf–Lax formula](../viscosity-solutions-of-hamilton-jacobi-equations/hopf-lax-is-viscosity-solution.md): the action minimization $\min_y\big(F(y)+(x-y)^2/(2t)\big)$, whose minimizers give the solution.
- [Kružkov L¹ contraction and uniqueness](scalar-conservation-laws-and-entropy-solutions/kruzkov-l1-contraction-and-uniqueness.md): uniqueness of the entropy solution, so that the solution given by the minimization is the one the statement means.
- [Rankine–Hugoniot jump condition across a smooth shock curve](scalar-conservation-laws-and-entropy-solutions/rankine-hugoniot-jump-condition.md): the shock found moves with the Burgers Rankine–Hugoniot speed.

## Expansion

A good expansion links:

- The Lax–Oleinik formula: for bounded initial data with primitive $F$, the Kružkov entropy solution of Burgers' equation is $u(x,t)=(x-y)/t$ for almost every $x$, with $y$ a minimizer of $F(y)+(x-y)^2/(2t)$.
- The minimizer structure just after $T$: two turning labels per period and a unique tie of the action per period.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=360), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1, (12.1.1)–(12.1.3), printed p. 350, for characteristics; (12.1.6)–(12.1.8), printed pp. 351–352, for conservation and jump speed; (12.1.10)–(12.1.13), printed pp. 353–354, for the forward quadratic entropy jump and inequality. The sign check is posed as an exercise in Exercise 12.1.1, printed p. 353.

The main result is derived here.
