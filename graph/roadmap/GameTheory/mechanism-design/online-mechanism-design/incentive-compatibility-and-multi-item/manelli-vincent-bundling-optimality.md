# Manelli-Vincent sufficient condition for optimal bundling

Manelli and Vincent gave conditions under which a deterministic menu of bundle prices, the natural multi-good analogue of a posted price, maximizes a monopolist's revenue over all incentive-compatible and individually rational mechanisms, including randomized ones.

**Setting.** A seller with zero costs offers two goods to one buyer with utility $x\cdot q-t$, where $x=(x_1,x_2)\in[0,1]^2$ are private values, $q\in\{0,1\}^2$ (or assignment probabilities in $[0,1]^2$) and $t$ is a payment. Values are independent with density $f(x)=f_1(x_1)f_2(x_2)$, each $f_i$ continuously differentiable and strictly positive on $[0,1]$, and

$$
f_i(x_i)+x_i f_i'(x_i)\ge 0\qquad\text{for }x_i\in[0,1],\ i=1,2 .
$$

A price schedule $P$ posts a price $P_J$ for each bundle $J\subseteq\{1,2\}$, with $P_\emptyset=0$; the buyer picks a bundle maximizing $\sum_{i\in J}x_i-P_J$. The schedule is optimal among price schedules if it maximizes expected revenue within this class.

**Theorem (Manelli and Vincent 2006).** Suppose, in addition, that $x_i f_i'(x_i)/f_i(x_i)$ is increasing for $i=1,2$. If a price schedule $P$ is optimal among price schedules and each nonempty bundle is purchased by a set of buyer types of positive probability, then $P$ maximizes expected revenue among all incentive-compatible and individually rational mechanisms.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Incentive-compatible, individually rational mechanisms correspond to buyer utility functions $u$ on $[0,1]^2$ that are nonnegative, increasing and convex and have at each point a subgradient in $[0,1]^2$, the allocation, and revenue is a linear functional of $u$ obtained by integration by parts.
- Revenue maximization is thus a linear program; a price schedule is optimal if one can construct dual variables, supported on the market segments where each bundle is bought, certifying that no admissible $u$ does better.
- The first-order conditions for optimality among price schedules, together with the monotonicity of $x_if_i'/f_i$, make the needed covariance inequalities hold on each segment, which yields the dual certificate.

## Sources

- [Manelli and Vincent, Bundling as an optimal selling mechanism for a multiple-good monopolist, Journal of Economic Theory 127 (2006), 1-35](https://doi.org/10.1016/j.jet.2005.08.007)
