
# A constant wage stays in every bargaining set

In the [matching economy with a bargaining set](matching-economy-with-a-bargaining-set.md), let the wage be constant, $w_s = w$, with

$$\lambda \le w \le \min_s\, \bigl[1 - \beta (1 - \delta)\bigr] \tilde J_s.$$

Suppose $(U, V, J, x)$ solves the value equations, the job value equation and the free-entry equation, and that $\varphi(x_s) + \delta \le 1$ for every $s$. Then $w \in B_s$ for every $s$, so the constant wage is an equilibrium. Moreover:

- $J_s = \tilde J_s - \beta (1 - \delta) w/(1 - \beta (1 - \delta))$;

## Depends on

- [Matching economy with a bargaining set](matching-economy-with-a-bargaining-set.md)

## Proof depends on

The proof uses finite-dimensional linear algebra (the Neumann series of a matrix with spectral radius below $1$); it cites no other theorem.

*Lower end.* Let $Y_s = w - (U_s - V_s)$. Subtracting the equation for $V_s$ from that for $U_s$, with $w_{s'} = w$,

$$Y_s = w - \lambda + \beta \bigl(1 - \varphi(x_s) - \delta\bigr) \sum_{s'} \pi_{s, s'} Y_{s'}.$$

The matrix $A_{s, s'} = \beta (1 - \varphi(x_s) - \delta)\, \pi_{s, s'}$ is nonnegative, with row sums at most $\beta < 1$. So $Y = \sum_{k \ge 0} A^k (w - \lambda) \mathbf 1 \ge 0$, that is, $w \ge \underline w_s$.

*Upper end.* $Z = \tilde J - J$ satisfies $Z_s = \beta (1 - \delta) \sum_{s'} \pi_{s, s'} (Z_{s'} + w)$, whose unique solution is the constant $\beta (1 - \delta) w/(1 - \beta (1 - \delta))$, by the same contraction argument. Hence

$$J_s - w = \tilde J_s - \frac{w}{1 - \beta (1 - \delta)} \ge 0$$

by the hypothesis, that is, $w \le \bar w_s$.

## Sources
- R. E. Hall, "Employment fluctuations with equilibrium wage stickiness", *American Economic Review* 95(1):50–65, 2005, <https://doi.org/10.1257/0002828053828482> (version read: the typeset journal article): Section I.D, the Proposition with (11) and its proof (12)–(18). The source uses that all entries of $A$ are nonnegative; this page states the needed condition $\varphi(x_s) + \delta \le 1$ as a hypothesis.
