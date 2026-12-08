# Linear independence constraint qualification at a bound of the identified set

Let $\Delta = \{\delta : A\delta \le d\}$ be a [polyhedral trend restriction](../parallel-trends-violations/polyhedral-trend-restrictions.md), $\beta \in \mathbb{R}^{\underline T + \bar T}$ and $l \in \mathbb{R}^{\bar T}$, and suppose the [linear program (16)](../parallel-trends-violations/identified-set-as-linear-program.md) for the upper bound $\theta^{ub}(\beta, \Delta)$ has an optimal solution. For an optimal solution $\tau^*_{\mathrm{post}}$, the *binding set* $B^*$ is the set of rows $j$ of $A$ with

$$
-A_{(j,\mathrm{post})}\tau^*_{\mathrm{post}} = d_j - A_{(j,\cdot)}\beta;
$$

the other rows satisfy the strict inequality.

- *LICQ holds in direction $l$* if some optimal solution $\tau^*_{\mathrm{post}}$ has a binding set $B^*$ for which the matrix $-A_{(B^*,\mathrm{post})}$ of binding gradients has full row rank.
- For $\epsilon > 0$, *LICQ holds in direction $l$ with $\epsilon$-slack* if moreover that solution satisfies

    $$
    -A_{(j,\mathrm{post})}\tau^*_{\mathrm{post}} < d_j - A_{(j,\cdot)}\beta - \epsilon
    $$

    for every row $j \notin B^*$.

LICQ in direction $-l$, with or without $\epsilon$-slack, is defined in the same way from the program for the lower bound, with the supremum replaced by an infimum.

## Depends on

- [Polyhedral trend restrictions](../parallel-trends-violations/polyhedral-trend-restrictions.md)
- [Identified set under a polyhedral restriction as the values of a linear program](../parallel-trends-violations/identified-set-as-linear-program.md)

## Proof depends on

None: this page defines objects and states no result that needs a proof.

## Sources

- A. Rambachan and J. Roth, "A more credible approach to parallel trends", *Review of Economic Studies* 90(5):2555–2591, 2023, <https://doi.org/10.1093/restud/rdad018>: Section 3.5.1, Definition 2 (LICQ), footnote 21 (some, not every, optimal solution), and the definition of $\mathcal{P}_\epsilon$ after it. The source writes the slack condition for the non-binding rows as

    $$
    -A_{(-B^*,\mathrm{post})}\tau^*_{\mathrm{post}} < d - A\beta_P - \epsilon
    $$

    without restricting $d - A\beta_P$ to those rows; the page restricts it row by row, which is what the comparison requires.
