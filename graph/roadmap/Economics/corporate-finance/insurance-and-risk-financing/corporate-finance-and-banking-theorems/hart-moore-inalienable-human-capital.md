# Hart-Moore debt and the inalienability of human capital

Because an entrepreneur can always walk away and renegotiate, creditors can never be owed more than the liquidation value of the assets; this bounds repayment paths and determines debt capacity and maturity.

**Setting (deterministic version).** A project costs $I>0$ at date 0 and yields returns $r_1,\dots,r_T\ge 0$ at dates $1,\dots,T$; assets have liquidation values $L_0,L_1,\dots,L_T\ge 0$ with $L_T=0$; interest is zero and the entrepreneur has wealth $w\in[0,I)$. A debt contract specifies payments $p_t\in[0,r_t]$ and outstanding balances $D_t=\sum_{s>t}p_s$. At every date the entrepreneur can threaten to withdraw her human capital and make a take-it-or-leave-it renegotiation offer; the creditor's alternative is to liquidate.

**Theorem (Hart and Moore 1994).**

1. A debt contract is renegotiation-proof iff $D_t\le L_t$ for every $t=0,\dots,T$.
2. The project can be financed iff

    $$
    I-w\le\min_{0\le t\le T}\Big(L_t+\sum_{s=1}^{t}r_s\Big),
    $$

    and when it can, the fastest repayment schedule $p_t=\min\big(r_t,\,D_{t-1}\big)$ is renegotiation-proof.

## Expansion

- Show that the creditor accepts any offer worth at least $L_t$, so the entrepreneur renegotiates the balance down to $L_t$ whenever $D_t>L_t$.
- Conversely, when $D_t\le L_t$ at all dates the creditor can credibly reject any reduction.
- For the fastest schedule, $D_t=\max\big(I-w-\sum_{s\le t}r_s,0\big)$, which is at most $L_t$ for all $t$ iff the displayed condition holds; any other schedule has weakly larger balances.

## Depends on

None.

## Proof depends on

None.

## Sources

- [O. Hart, J. Moore, A Theory of Debt Based on the Inalienability of Human Capital, Quarterly Journal of Economics 109 (1994) 841–879](https://doi.org/10.2307/2118350)
