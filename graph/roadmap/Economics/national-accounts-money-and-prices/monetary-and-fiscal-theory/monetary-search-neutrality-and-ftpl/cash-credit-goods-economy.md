# Cash-credit goods economy

A cash-credit goods economy is a representative-agent monetary economy in which one consumption good must be bought with money held at the start of the goods market, while a second good is bought on credit and settled with money at the end of the period.

**Setting.** Let $s_t$ be a Markov chain on a finite set $S$ with transition matrix $Q$. Output $y(s)>0$ converts one-for-one into a cash good $c_1$ or a credit good $c_2$ (a labor-leisure version replaces $y$ by $1-\ell-g$). Nominal money grows by the factor $\omega(s)>0$ through lump-sum transfers. Preferences are $\mathbb{E}_0\sum_{t\ge0}\beta^tU(c_{1t},c_{2t})$ with $\beta\in(0,1)$ and $U$ strictly increasing, strictly concave and $C^2$.

**Definition (Cash-credit equilibrium).** Each period an asset market (money, transfers, one-period nominal bonds at price $q_t=1/(1+i_t)$) precedes a goods market. With money $M_t$, maturing bonds $B_t$, transfer $T_t$ and price level $P_t>0$, the household faces

$$
P_tc_{1t}\le M_t+B_t+T_t-q_tB_{t+1},\qquad M_{t+1}=M_t+B_t+T_t-q_tB_{t+1}-P_tc_{1t}-P_tc_{2t}+P_ty_t .
$$

Require $M_t\ge0$ and impose a household no-Ponzi or natural debt limit in addition to the flow constraints: discounted terminal nominal debt cannot finance positive present-value expenditures. An equilibrium is a price process $(P_t,i_t)$ and household choices maximizing utility over solvent plans, with $c_{1t}+c_{2t}=y_t$, money demand equal to supply, and bonds in zero net supply.

## Depends on

None.

## Proof depends on

None.

## Sources

- Robert E. Lucas Jr. and Nancy L. Stokey, Money and interest in a cash-in-advance economy, Econometrica 55(3), 491-513, 1987: [doi:10.2307/1913597](https://doi.org/10.2307/1913597)
