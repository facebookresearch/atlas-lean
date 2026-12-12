# Arrow optimal deductible theorem

A risk-averse buyer of insurance priced at a proportional loading over expected indemnity does best with a straight deductible: full coverage of losses above a threshold and none below.

**Setting.** An insured with initial wealth $w$ and strictly increasing, strictly concave utility $u$ faces a loss $X$ with $0\le X\le w$ and $E[X]<\infty$. An indemnity is a measurable $I$ with $0\le I(x)\le x$; its premium is $P=(1+\lambda)E[I(X)]$ with loading $\lambda\ge 0$. Final wealth is $W_I=w-P-X+I(X)$.

**Theorem (Arrow 1963).**

1. For every premium level $P\in[0,(1+\lambda)E[X]]$, the deductible indemnity $I_d(x)=\max(x-d,0)$ with $d$ chosen so that $(1+\lambda)E[I_d(X)]=P$ maximizes $E[u(W_I)]$ among all indemnities with premium $P$; indeed $W_{I_d}$ dominates every such $W_I$ in second-order stochastic dominance.
2. If $\lambda=0$, full coverage $d=0$ is optimal; if $\lambda>0$, $P(X>0)>0$ and $u$ is differentiable with positive finite derivative at fully insured wealth $w-(1+\lambda)E[X]$ (an interior point of its domain), full coverage is not optimal and any optimal straight deductible is positive.

## Depends on

None.

## Proof depends on

None.

## Sources

- [K. J. Arrow, Uncertainty and the Welfare Economics of Medical Care, American Economic Review 53 (1963) 941–973](https://www.aeaweb.org/aer/top20/53.5.941-973.pdf)
