# Pure jump chemostat: non-explosion and moments

This page asks whether the five-mechanism pure jump model of the chemostat, a Markov jump process for biomass and substrate concentrations, is defined for all times, and how its moments behave given those of its initial state.

Let $D>0$ be the dilution rate, $s^{\rm in}>0$ the feed concentration, $k>0$ the yield coefficient and $\mu$ the specific growth rate (non-negative, $\mu(0)=0$, $\mu(s)>0$ for $s>0$, $\mu\le\mu_{\max}<\infty$, continuous at $0$; e.g. Monod or Haldane).

**Pure jump model.** Fix scale parameters $K=(K_1,\dots,K_5)$, $K_i>0$. The process $X_t=(B_t,S_t)$ on $\mathbb{R}_+^2$ (biomass $B_t$, substrate $S_t$) jumps according to five mechanisms with rates $\lambda_i(x)$ and jumps $\nu_i(x)$, $x=(b,s)$, where $a\wedge c=\min(a,c)$:

| mechanism | rate $\lambda_i(x)$ | jump $\nu_i(x)$ |
|---|---|---|
| biomass growth | $K_1\mu(s)b$ | $(1/K_1,\,0)$ |
| substrate consumption | $K_2k\mu(s)b$ | $(0,\,-(1\wedge K_2s)/K_2)$ |
| substrate inflow | $K_3Ds^{\rm in}$ | $(0,\,1/K_3)$ |
| biomass outflow | $K_4Db$ | $(-(1\wedge K_4b)/K_4,\,0)$ |
| substrate outflow | $K_5Ds$ | $(0,\,-(1\wedge K_5s)/K_5)$ |

so each mechanism has the mean increment prescribed by the stochastic mass-action law, while $K_i$ sets its variance (small frequent jumps for large $K_i$).

Write $|x|$ for the Euclidean norm of $x\in\mathbb{R}^2$ and $\mathbb{E}$ for expectation. The process is non-explosive when its successive jump times tend to infinity almost surely, so that it is defined for all $t\ge0$.

**Theorem.** The process is non-explosive (defined for all $t\ge0$), has finite moments whenever $X_0$ does: if $\mathbb{E}|X_0|^p<\infty$ for some $p\ge1$, then for every $T>0$ there is $C>0$ with $\mathbb{E}|X_t|^p\le C$ for all $t\le T$.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. Campillo, M. Joannides and I. Larramendy-Valverde, *Stochastic models of the chemostat*, arXiv:1011.5108 (2010), <https://doi.org/10.48550/arXiv.1011.5108>. Appendix "Representation of the process $X_t$": theorem of Hamza and Klebaner and its verification for the rate/jump table (non-explosion and moments of all orders).
