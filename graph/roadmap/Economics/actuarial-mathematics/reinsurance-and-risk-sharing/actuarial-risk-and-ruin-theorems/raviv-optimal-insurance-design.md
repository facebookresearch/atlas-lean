# Raviv optimal insurance with risk-averse insurer and costs

When the insurer is risk averse or insurance is costly to provide, Pareto-optimal policies feature a deductible exactly because costs depend on coverage, and coinsurance above it because of insurer risk aversion or convex costs.

**Setting.** The insured has utility $U$ and the insurer utility $V$, both twice differentiable and strictly increasing, $U$ strictly concave and $V$ concave. The loss $X\ge 0$ has a density. A policy is a premium $P$ and indemnity $I(x)$ with $0\le I(x)\le x$; providing $I$ costs the insurer $c(I)$, with $c(0)\ge 0$, $c'\ge 0$, $c''\ge 0$. Let $R_U=-U''/U'$ and $R_V=-V''/V'$. Pareto-optimal policies maximize $E[U(w-P-X+I(X))]$ subject to $E[V(W_0+P-I(X)-c(I(X)))]\ge k$.

**Theorem (Raviv 1979).** For a regular Pareto optimum with an interior premium choice and finite expected utilities, take the smooth representative of the optimal indemnity on interior coverage intervals. At points with $0<I(x)<x$ and $R_U>0$,

$$
I'(x)=\frac{R_U}{R_U+R_V\,(1+c')+c''/(1+c')},
$$

with $R_U$, $R_V$, $c'$, $c''$ evaluated at the corresponding wealth levels and indemnity. Consequently:

1. If $c'\equiv 0$, there is no deductible; if $c'>0$, there is a deductible $d>0$ with $I(x)=0$ for $x\le d$.
2. At points above the deductible with $0<I(x)<x$ and $R_U>0$ one has $0<I'(x)<1$ (coinsurance) iff $R_V>0$ or $c''>0$; if the insurer is risk neutral and costs are linear, $I(x)=\max(x-d,0)$.

## Expansion

- Form the Lagrangian and maximize pointwise in $I(x)$ subject to $0\le I(x)\le x$, giving $U'=\mu V'(1+c'(I))$ in the interior.
- Differentiate the interior condition in $x$ and divide by $U'$ to obtain the slope formula.
- Analyze the lower corner $I(x)=0$: at a loss $x>0$ in the support it binds iff $U'(w-P-x)\le\mu V'(W_0+P-c(0))(1+c'(0))$. This involves the multiplier $\mu$ as well as $c'(0)$, so small losses can stay uncovered even when $c'(0)=0$.

## Depends on

- [Arrow optimal deductible theorem](arrow-optimal-deductible.md)

## Proof depends on

None.

## Sources

- A. Raviv, The Design of an Optimal Insurance Policy, American Economic Review 69 (1979) 84–96
- Related record (the risk-neutral benchmark it generalizes): [K. J. Arrow, Uncertainty and the Welfare Economics of Medical Care, American Economic Review 53 (1963) 941–973](https://www.aeaweb.org/aer/top20/53.5.941-973.pdf)
