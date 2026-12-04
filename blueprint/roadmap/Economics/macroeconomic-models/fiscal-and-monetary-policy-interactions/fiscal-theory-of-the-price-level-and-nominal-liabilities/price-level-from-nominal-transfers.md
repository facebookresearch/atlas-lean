# Price level from nominal transfers

In the [cash-in-advance economy with an interest-rate peg](cash-in-advance-economy-with-an-interest-rate-peg.md), let the fiscal authority also pay
nominal transfers $T_t$, and suppose there are no outstanding government liabilities in the initial period $k$. Writing $\omega_s$ for real government liabilities at the start of period $s$, the
intertemporal budget constraint becomes

$$\omega_s = \sum_{t\ge s}\int\Bigl(\tau_t - \frac{T_t}{p_t} + \frac{M_t}{p_t}\frac{i_t}{1 + i_t} - g_t\Bigr)\Bigl(\prod_{j=s}^{t-1}m_j\Bigr)de^t,\qquad \omega_k = 0 .$$

Let real and nominal state prices be related by no arbitrage, $n_t = m_tp_t/p_{t+1}$, state by state. Let

$$\tilde W_k = \sum_{t\ge k}\int T_t\Bigl(\prod_{j=k}^{t-1}n_j\Bigr)de^t$$

be the date-$k$ dollar value of the transfer stream, and assume the sums converge.

1. The constraint at $s = k$ is equivalent to

    $$\frac{\tilde W_k}{p_k} = \sum_{t\ge k}\int\Bigl(\tau_t + \frac{M_t}{p_t}\frac{i_t}{1 + i_t} - g_t\Bigr)\Bigl(\prod_{j=k}^{t-1}m_j\Bigr)de^t .$$

2. Fix the real allocation, the real state prices $m_j$, the real balances $M_t/p_t$ and the inflation rates $p_{t+1}/p_t$. Then $\tilde W_k$ is fixed. Let $R_k$ be the right-hand
    side. If $R_k \ne 0$, the condition holds only at $p_k = \tilde W_k/R_k$.

*Proof.*

*Part 1.* By the no-arbitrage relation, $\prod_{j=k}^{t-1}n_j = (p_k/p_t)\prod_{j=k}^{t-1}m_j$. So

$$\tilde W_k = p_k\sum_{t\ge k}\int\frac{T_t}{p_t}\Bigl(\prod_{j=k}^{t-1}m_j\Bigr)de^t .$$

Moving the transfer term of the constraint to the left gives the claim.

*Part 2.* By the product formula, the $n_j$ depend only on the $m_j$ and the inflation rates, so $\tilde W_k$ is fixed, and so is $R_k$. The condition then reads $p_kR_k = \tilde W_k$, so $p_k = \tilde W_k/R_k$ when $R_k \ne 0$. $\square$

The source states part 1 as its equations (2′), (12′) and (12″) in Section IV, states that any equilibrium assignment of inflation fixes $\tilde W_k$, so that (12″) pins down the initial price level; it uses this to argue that nominal flows, not revalued nominal stocks,
let a non-Ricardian policy determine the initial price level. Its further remarks on the determination of inflation and on the literature are not
stated here. The proofs are this page's own.

## Depends on

- [Cash-in-advance economy with an interest-rate peg](cash-in-advance-economy-with-an-interest-rate-peg.md)

## Proof depends on

None.

## Sources

- D. Niepelt, "The fiscal myth of the price level", *Quarterly Journal of Economics* 119(1):277–300, 2004, <https://doi.org/10.1162/003355304772839597>, Section IV, equations (2′), (12′) and (12″) (printed pp.296–297).
