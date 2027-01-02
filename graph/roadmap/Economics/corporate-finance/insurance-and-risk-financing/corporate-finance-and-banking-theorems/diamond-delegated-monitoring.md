# Diamond delegated monitoring by diversified intermediaries

A bank that monitors many independent borrowers and issues debt to depositors faces a per-borrower incentive cost that vanishes as its loan portfolio grows. For large portfolios intermediated finance therefore beats direct monitoring by every investor, and it beats unmonitored direct debt when the expected penalty per borrower of that debt exceeds the cost of monitoring.

**Setting.** Each of $N$ entrepreneurs needs one unit and has a project paying an i.i.d. return $\tilde y\in[0,\bar{y}]$ observed only by the entrepreneur; investors require gross return $R$, and $E[\tilde y]>R+K$, where $K>0$ is the cost of monitoring one project. Unmonitored contracts must use nonpecuniary penalties, and each project needs $m\ge 2$ small investors. An intermediary monitors all $N$ projects and issues debt to depositors enforced by nonpecuniary penalties; let $D_N$ be the minimal expected penalty (delegation cost).

**Theorem (Diamond 1984).** The per-borrower delegation cost vanishes:

$$
\lim_{N\to\infty}\frac{D_N}{N}=0.
$$

Consequently, for all sufficiently large $N$, the intermediary's cost per borrower $K+D_N/N$ is below both the cost $mK$ of direct monitoring by every investor and the expected penalty cost of unmonitored direct debt, whenever $K$ is smaller than that penalty cost.

## Expansion

- Show that the optimal unmonitored contract is debt with penalty equal to the shortfall below face value.
- Apply the same contract to the intermediary, whose collected repayments are a sum of $N$ i.i.d. bounded terms.
- Use the law of large numbers to show that the probability-weighted shortfall per borrower tends to zero when the face value per borrower is below $E[\tilde y]-K$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [D. W. Diamond, Financial Intermediation and Delegated Monitoring, Review of Economic Studies 51 (1984) 393–414](https://doi.org/10.2307/2297430)
