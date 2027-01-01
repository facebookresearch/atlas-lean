# Wallace Modigliani-Miller theorem for open-market operations

When fiat money is held only as a store of value alongside a storage asset with the same return, an open-market swap of money for government-held storage leaves equilibrium consumption and the price level path unchanged, provided real transfers are held fixed.

**Setting.** Overlapping generations; the young save in fiat money and in a storage technology with gross real return $x>0$. Policy is a sequence $(M_t,K^g_t,T_t)$ of money, government storage and real transfers, with budget $p_tK^g_t=M_t-M_{t-1}+p_txK^g_{t-1}-p_tT_t$. Let $(c,K^p,p)$ be an equilibrium under this policy in which money and private storage are both held at every date, so $p_{t-1}/p_t=x$.

**Theorem (Wallace 1981).** Let $(\hat M_t,\hat K^g_t)$ be feasible nonnegative government positions, with unchanged initial individual wealth and transfers and a feasible allocation of the offsetting private portfolio adjustments, and suppose they satisfy, for all $t$,

$$
\hat M_t-M_t=p_t\left(\hat K^g_t-K^g_t\right)\quad\text{and}\quad K^p_t-\left(\hat K^g_t-K^g_t\right)\ge0 .
$$

Then under policy $(\hat M_t,\hat K^g_t,T_t)$, the consumption allocation $c$ and price path $p$, with private storage $K^p_t-(\hat K^g_t-K^g_t)$, form an equilibrium; the government budget holds with unchanged transfers.

**Proof sketch.** With $d_t=\hat K^g_t-K^g_t$, the change in money issued is $p_td_t-p_{t-1}d_{t-1}=p_t(d_t-xd_{t-1})$, exactly the extra storage purchase net of its return, so the budget holds. Private agents face equal returns on money and storage, so swapping $d_t$ of storage for money leaves their budget sets and optimal consumption unchanged; markets clear.

## Depends on

None.

## Proof depends on

None.

## Sources

- Neil Wallace, A Modigliani-Miller theorem for open-market operations, American Economic Review 71(3), 267-274, 1981; Federal Reserve Bank of Minneapolis staff report version (1979): [doi:10.21034/sr.44](https://doi.org/10.21034/sr.44)
