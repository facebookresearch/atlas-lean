# Bulow-Rogoff impossibility of reputational debt

If a sovereign that defaults can still buy fairly priced cash-in-advance insurance contracts from foreign investors, then reputation for repayment alone cannot sustain any positive level of debt.

**Setting.** A small open economy has a bounded stochastic endowment and faces a constant world interest rate $r>0$; the present value of its endowment at rate $r$ is finite. Lenders' only sanction after default is to refuse new loans; the country can still buy cash-in-advance contracts, paying in advance and receiving state-contingent payments next period, at actuarially fair prices, with assets that cannot be seized. A debt contract specifies state-contingent repayments, the present value of the remaining ones being at most that of the endowment at every history; it is reputation-sustainable if the country prefers repaying at every history to defaulting and using such contracts thereafter. This is a variant of the [Sovereign default economy](sovereign-default-economy.md) in which saving after default is allowed.

**Theorem (Bulow and Rogoff 1989).** No reputation-sustainable debt contract has strictly positive expected present value of net repayments to lenders at any history.

## Expansion

- Let $V(s^t)$ be the expected present value of the net repayments that remain at $s^t$, and $M$ the supremum of $V$ over all histories; boundedness of the endowment and $r>0$ make $M$ finite. If $d$ is the net repayment due now and $V'$ the value of $V$ at the next date, then $V=d+\frac{1}{1+r}\mathbb{E}_t[V']$.
- Suppose $M>0$. At a history with $V>M/(1+r)$, default and buy contracts that pay $M-V'\ge0$ at the next date. They cost $\frac{M}{1+r}-(V-d)$, so consumption is higher than under repayment by $V-\frac{M}{1+r}>0$.
- At every later history the contracts bought before pay $M-V$. Buy contracts that pay $M-V'$ again; then consumption is higher than under repayment by $M-\frac{M}{1+r}>0$. So default gives the country strictly higher consumption in every state, and repayment cannot be optimal.

## Depends on

- [Sovereign default economy](sovereign-default-economy.md)

## Proof depends on

- [Sovereign default economy](sovereign-default-economy.md)

## Sources

Original paper: Jeremy Bulow and Kenneth Rogoff (1989), Sovereign debt: is to forgive to forget?, American Economic Review 79(1), 43-50. Working-paper version of the same paper:

- [Bulow and Rogoff (1988), Sovereign Debt: Is To Forgive To Forget?, NBER working paper](https://doi.org/10.3386/w2623)
