# Pure jump chemostat: jump SDE representation

This page concerns the pathwise construction of the five-mechanism pure jump chemostat: where its paths live and whether the Markov jump process can be written as a stochastic differential equation driven by Poisson random measures.

Let $D>0$ be the dilution rate, $s^{\rm in}>0$ the feed concentration, $k>0$ the yield coefficient and $\mu$ the specific growth rate (non-negative, $\mu(0)=0$, $\mu(s)>0$ for $s>0$, $\mu\le\mu_{\max}<\infty$, continuous at $0$; e.g. Monod or Haldane).

**Pure jump model.** Fix scale parameters $K=(K_1,\dots,K_5)$, $K_i>0$. The process $X_t=(B_t,S_t)$ (biomass $B_t$, substrate $S_t$) jumps according to five mechanisms with rates $\lambda_i(x)$ and jumps $\nu_i(x)$, $x=(b,s)$, where $a\wedge c=\min(a,c)$:

| mechanism | rate $\lambda_i(x)$ | jump $\nu_i(x)$ |
|---|---|---|
| biomass growth | $K_1\mu(s)b$ | $(1/K_1,\,0)$ |
| substrate consumption | $K_2k\mu(s)b$ | $(0,\,-(1\wedge K_2s)/K_2)$ |
| substrate inflow | $K_3Ds^{\rm in}$ | $(0,\,1/K_3)$ |
| biomass outflow | $K_4Db$ | $(-(1\wedge K_4b)/K_4,\,0)$ |
| substrate outflow | $K_5Ds$ | $(0,\,-(1\wedge K_5s)/K_5)$ |

so each mechanism has the mean increment prescribed by the stochastic mass-action law, while $K_i$ sets its variance (small frequent jumps for large $K_i$).

**Jump SDE.** Let $N^1,\dots,N^5$ be independent Poisson random measures on $(0,\infty)\times[0,\infty)$ with intensity $du\,dv$ (Lebesgue measure), let $X_{u-}$ be the left limit of $X$ at time $u$ and $\mathbf{1}_A$ the indicator of the event $A$. The jump SDE is

$$X_t=X_0+\sum_{i=1}^5\int_{(0,t]\times[0,\infty)}\nu_i(X_{u-})\mathbf{1}_{\{v\le\lambda_i(X_{u-})\}}N^i(du\,dv).$$

**Proposition.** The process stays in $\mathbb{R}_+^2$, and solves the jump SDE above for all $t\ge0$.

## Depends on

- [Pure jump chemostat: non-explosion and moments](pure-jump-chemostat-non-explosion-and-moments.md)

## Proof depends on

None.

## Sources

- F. Campillo, M. Joannides and I. Larramendy-Valverde, *Stochastic models of the chemostat*, arXiv:1011.5108 (2010), <https://doi.org/10.48550/arXiv.1011.5108>. Appendix "Representation of the process $X_t$", Proposition (jump SDE representation); Section "Models at different scales", rate/jump table (admissible jumps in the positive orthant).
