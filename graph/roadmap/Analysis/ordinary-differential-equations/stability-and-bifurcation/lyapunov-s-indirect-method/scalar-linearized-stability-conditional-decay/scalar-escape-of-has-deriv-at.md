# A scalar equilibrium with positive derivative repels forward solutions

Let
$f : \mathbb{R} \to \mathbb{R}$ have a zero at a point $x^\star$ and a positive derivative at
$x^\star$. Then there is $\delta > 0$ such that every solution $x$ of $\dot x = f(x)$ defined for
all $t \ge 0$, that is, with derivative $f(x(t))$ at every $t \ge 0$, satisfies:

* if $x(0) \in (x^\star, x^\star + \delta)$, then $x(t) \ge x^\star + \delta$ for some $t \ge 0$;
* if $x(0) \in (x^\star - \delta, x^\star)$, then $x(t) \le x^\star - \delta$ for some $t \ge 0$.

The statement is conditional: it does not assert that such solutions exist.

## Sources

- derived here, from `MathlibExt.Analysis.ODE.mul_exp_le_of_hasDerivAt`.
