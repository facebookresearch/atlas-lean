# The lexicographic order on the plane has no utility

The lexicographic order on the plane is complete, transitive and strictly monotone, yet no real-valued function represents it, because it would need uncountably many disjoint rational gaps.

**Setting.** On $\mathbb{R}^2$ define $x \succ_L y$ if $x_1 > y_1$, or $x_1 = y_1$ and $x_2 > y_2$, and $x \succsim_L y$ if $x \succ_L y$ or $x = y$.

**Theorem (Debreu 1954).** The relation $\succsim_L$ is complete, transitive and antisymmetric, and strictly monotone: $x \ge y$ coordinatewise with $x \ne y$ implies $x \succ_L y$. There is no function $u \colon \mathbb{R}^2 \to \mathbb{R}$ with $x \succsim_L y \iff u(x) \ge u(y)$.

**Remarks.** Suppose such $u$ existed. For each $t \in \mathbb{R}$, $u(t,1) > u(t,0)$, so choose a rational $q(t)$ strictly between them. If $t < s$ then $(s,0) \succ_L (t,1)$, so $q(t) < u(t,1) < u(s,0) < q(s)$. Thus $q$ is an injection of $\mathbb{R}$ into $\mathbb{Q}$, which is impossible. The order also fails to be continuous: its upper contour sets are not closed.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Debreu, G. (1954). Representation of a preference ordering by a numerical function. In Thrall, Coombs and Davis (eds.), Decision Processes. Wiley.](https://doi.org/10.1017/ccol052123736x.007)
- [Fishburn, P. C. (1974). Lexicographic orders, utilities and decision rules: a survey. Management Science 20, 1442-1471.](https://doi.org/10.1287/mnsc.20.11.1442)
