# Monopolistic competition with additive preferences

There are $L$ workers, each supplying $E$ efficiency units of labor; labor is the numéraire, so $E$ is each worker's
income and expenditure. A continuum of horizontally differentiated varieties, indexed by $i \in [0, N]$, is available.
Given prices $(p_i)_{i \le N}$, every consumer chooses consumptions $x_i \ge 0$ to maximize

$$U = \int_0^N u(x_i)\,di \quad \text{subject to} \quad \int_0^N p_i x_i\,di = E,$$

where $u$ is thrice continuously differentiable, strictly increasing and strictly concave on $(0, \infty)$, and
$u(0) = 0$. The *relative love for variety* at a consumption level $x > 0$ with $u'(x) \ne 0$ is the
[Arrow–Pratt coefficient of relative risk aversion](../../../choice-and-utility/arrow-pratt-measures-of-risk-aversion/relative-risk-aversion.md)
of $u$ at $x$,

$$r_u(x) = -\frac{x\,u''(x)}{u'(x)}.$$

Each firm produces one variety, and no two firms sell the same variety. A firm that produces $q > 0$ bears the cost
$C(q) = F + V(q)$, where $F > 0$ and $V$ is twice continuously differentiable and strictly increasing, and $C(0) = 0$.
Each firm treats as a parameter the aggregate

$$\lambda = \frac{1}{E} \int_0^N x_i\,u'(x_i)\,di$$

and chooses its output $q_i \ge 0$ to maximize its profit. For $q_i > 0$ the variety sells at the price
$u'(q_i/L)/\lambda$, and the profit is

$$\pi(q_i) = \frac{u'(q_i/L)}{\lambda}\,q_i - V(q_i) - F;$$

a firm that produces nothing has cost $C(0) = 0$ and sells nothing.

A *free-entry equilibrium* consists of an output $\bar q$ such that no firm finds it profitable to change its output, a
mass of firms $\bar N$ satisfying labor market clearing $\bar N\,C(\bar q) = LE$, and a value $\bar\lambda$ of $\lambda$ at which
profit is zero, $\pi(\bar q) = 0$, with variety markets clearing at the consumption $\bar x = \bar q / L$ of each variety.

## Depends on

- [Arrow–Pratt coefficient of relative risk aversion](../../../choice-and-utility/arrow-pratt-measures-of-risk-aversion/relative-risk-aversion.md)

## Proof depends on

None.

## Sources

- E. Zhelobodko, S. Kokovin, M. Parenti and J.-F. Thisse, "Monopolistic competition: beyond the constant elasticity of substitution", *Econometrica* 80(6):2765–2784, 2012, <https://doi.org/10.3982/ecta9986>, Section 2: preferences and the relative love for variety (Section 2.1, pp. 2768–2769), producers and the
  producer's program (3) (Section 2.2, p. 2770), and the free-entry equilibrium with (7) and (8) (Section 2.3, p. 2771).
