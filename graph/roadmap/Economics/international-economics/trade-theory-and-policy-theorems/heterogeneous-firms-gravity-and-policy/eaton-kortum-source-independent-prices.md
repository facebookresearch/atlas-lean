# Eaton-Kortum trade shares and source-independent price distribution

With Fréchet-distributed productivities and iceberg trade costs, the probability that a destination buys a good from a source has a closed form, and the price distribution of goods actually bought is the same for every source, so that probability is also the expenditure share.

**Setting.** Countries $n,i\in\{1,\dots,N\}$ trade a continuum of goods $j\in[0,1]$ under perfect competition with [iceberg trade costs](iceberg-trade-cost-matrix.md) $d_{ni}$. Country $i$'s efficiency $z_i(j)$ is drawn independently across goods and countries from the Fréchet distribution

$$
F_i(z)=\exp\big(-T_iz^{-\theta}\big),\qquad z>0,
$$

with $T_i>0$ and $\theta>0$. The input cost in $i$ is $c_i>0$, so $i$ offers good $j$ in $n$ at $p_{ni}(j)=c_id_{ni}/z_i(j)$, and $n$ buys from the cheapest source, paying $p_n(j)=\min_ip_{ni}(j)$. Let

$$
\Phi_n=\sum_{i=1}^NT_i\,(c_i\,d_{ni})^{-\theta}.
$$

**Theorem (Eaton & Kortum 2002).** For every destination $n$:

- the price paid has distribution $\Pr[p_n(j)\le p]=1-\exp(-\Phi_np^{\theta})$ for $p\ge 0$;
- the probability that $i$ is the cheapest source is

    $$
    \pi_{ni}=\frac{T_i\,(c_i\,d_{ni})^{-\theta}}{\Phi_n};
    $$

- conditional on $i$ being the cheapest source, the price paid has the same distribution $1-\exp(-\Phi_np^{\theta})$.

Consequently, for a common price-only expenditure rule with finite, strictly positive expected expenditure, the share of expected expenditure going to source $i$ is $\pi_{ni}$; the cross-sectional share equals this ratio when the realized cross-section has the stated joint law. For the Gamma formula below assume $1<\sigma<1+\theta$; at $\sigma=1$ use the log-price limit instead. Under CES, the price index is $P_n=\gamma\,\Phi_n^{-1/\theta}$ with $\gamma=\Gamma\big(\frac{\theta+1-\sigma}{\theta}\big)^{1/(1-\sigma)}$.

## Depends on

- [Iceberg trade costs between locations](iceberg-trade-cost-matrix.md)

## Proof depends on

None.

## Sources

- [Eaton & Kortum (2002), Technology, geography, and trade, Econometrica](https://doi.org/10.1111/1468-0262.00352)
