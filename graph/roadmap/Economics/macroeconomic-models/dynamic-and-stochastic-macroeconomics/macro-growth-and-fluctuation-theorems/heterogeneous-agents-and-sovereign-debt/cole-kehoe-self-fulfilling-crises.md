# Cole-Kehoe self-fulfilling debt crisis zone

With a government that cannot commit and lenders who may refuse to roll over its debt, there is an intermediate crisis zone of debt levels in which default happens exactly when lenders coordinate on not rolling over; reducing debt or lengthening maturity shrinks it.

**Setting.** A government with one-period debt $b\ge0$ (in the Cole-Kehoe model) faces atomistic risk-neutral lenders. Each period a sunspot $\zeta$ is drawn i.i.d., uniform on $[0,1]$; lenders refuse to roll over when $\zeta\le\pi$ if a refusal would make default optimal. Default triggers permanent exclusion and a permanent output loss. Bond prices reflect equilibrium default probabilities, as in the [Sovereign default economy](sovereign-default-economy.md).

**Theorem (Cole and Kehoe 2000).** There are thresholds $0\le\bar b<\bar B$, depending on the economy's state, such that:

1. For $b\le\bar b$ the government repays whatever lenders do.
2. For $\bar b<b\le\bar B$ (the crisis zone) the government repays if lenders roll over but defaults if they refuse, so default occurs with probability $\pi$.
3. For $b>\bar B$ the government defaults even when lenders roll over.
4. Lengthening debt maturity raises $\bar b$, and inside the crisis zone the government optimally reduces debt toward $\bar b$ when $\pi>0$.

## Expansion

- Compare the government's value of repaying with and without new borrowing to the default value; the two comparisons define $\bar B$ and $\bar b$.
- Characterize equilibrium prices in each region: default-free, probability-$\pi$ default, and certain default.
- With longer maturity, less debt comes due in a refusal, so repayment without rollover is feasible at higher total debt; the government's problem in the zone favours debt reduction.

## Depends on

- [Sovereign default economy](sovereign-default-economy.md)

## Proof depends on

- [Sovereign default economy](sovereign-default-economy.md)

## Sources

- [Cole and Kehoe (2000), Self-Fulfilling Debt Crises, Review of Economic Studies 67(1), 91-116](https://doi.org/10.1111/1467-937x.00123)
