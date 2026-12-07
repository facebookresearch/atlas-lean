# Efficient allocation in the payments economy

In the [payments economy with bankers and money](payments-economy-with-bankers-and-money.md), a social planner chooses a nonnegative sequence
$\{y_{Ct}, y_{Pt}, (x_{it}, h_{it})_{i\in\{B,C,P\}}\}_{t\ge0}$ to maximize the equally weighted sum of all agents' discounted utilities,

$$\sum_{t\ge0}\beta^t\Bigl\{u(y_{Ct}) - \kappa y_{Pt} + \sum_{i\in\{B,C,P\}}[v(x_{it}) - h_{it}]\Bigr\},$$

subject to $y_{Ct} \le y_{Pt}$ and $\sum_i(x_{it} - h_{it}) = \underline\kappa(y_{Pt} - y_{Ct})$ in every period.

**Proposition 1.** Every efficient allocation has $y_{Ct} = y_{Pt} = y^\star$ and $v'(x_{it}) = 1$ for all $i$ and $t$, so $x_{it} = x^\star$ when $v$ is strictly concave. The
allocation with $y_{Ct} = y_{Pt} = y^\star$ and $x_{it} = h_{it} = x^\star$ for all $i$ and $t$ is efficient.

*Proof.* The problem separates across periods. Fix $t$ and drop it. Eliminating $\sum_ih_i$ with the resource constraint, the period objective is

$$u(y_C) - \kappa y_P + \underline\kappa(y_P - y_C) + \sum_i[v(x_i) - x_i] = u(y_C) - \kappa y_C - (\kappa - \underline\kappa)(y_P - y_C) + \sum_i[v(x_i) - x_i] .$$

- *Good 1.* Since $\underline\kappa < \kappa$ and $y_P \ge y_C$, the middle term is maximized, at $0$, exactly when $y_P = y_C$. The function $y \mapsto u(y) - \kappa y$ is strictly concave with
    derivative zero at $y^\star$, so it has the unique maximizer $y^\star$.

- *Good 2.* Each $x \mapsto v(x) - x$ is concave and differentiable, so its maximizers are exactly the points with $v'(x) = 1$, among them $x^\star$.
- *Labor.* Any nonnegative $h_i$ with $\sum_ih_i = \sum_ix_i$ meets the resource constraint at the same value, for instance $h_i = x^\star$. $\square$

The source states Proposition 1 as "the efficient allocation is" these values, with $h_{it} = x^\star$, and proves it from the first-order conditions
$u'(y_{Ct}) = \kappa$ and $v'(x_{it}) = 1$. Since labor enters linearly, only the total $\sum_ih_{it}$ is pinned down, and since the source allows $v'' = 0$, consumption of
good 2 is pinned down only through $v'(x_{it}) = 1$; this page states the result in that form. The proof is this page's own completion of the source's.

## Depends on

- [Payments economy with bankers and money](payments-economy-with-bankers-and-money.md)

## Proof depends on

None.

## Sources

- R. Lagos and S. Zhang, "The limits of onetary economics: on money as a constraint on market power", *Econometrica* 90(3):1177–1204, 2022, <https://doi.org/10.3982/ECTA17319>, Section 3.1, Proposition 1 (p.1183), and the supplementary material, Appendix A, Proof of Proposition 1 (supplement p.1).
