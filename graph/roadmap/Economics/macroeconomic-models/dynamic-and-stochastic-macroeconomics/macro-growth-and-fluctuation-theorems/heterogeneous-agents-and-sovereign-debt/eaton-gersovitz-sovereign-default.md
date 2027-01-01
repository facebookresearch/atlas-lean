# Eaton-Gersovitz debt ceiling with repudiation

When permanent exclusion from credit markets is the only penalty for repudiation, there is a ceiling up to which debt is repaid in every state, so that risk-neutral lenders supply it without a risk premium. If the ceiling is interior and values are continuous, the borrower is indifferent there between repaying and defaulting in some state. The ceiling does not fall when autarky becomes worse and repaying does not.

**Setting.** Take the [Sovereign default economy](sovereign-default-economy.md) with permanent exclusion ($\theta=0$), no output loss beyond exclusion ($h(y)=y$), and i.i.d. endowments that take every value in $Y$ with positive probability. Debt is $D=-B\ge0$. The debt ceiling is

$$
\bar D=\sup\left\{D\ge0:\ v^{c}(-D,y)\ge v^{d}(y)\text{ for all }y\in Y\right\}.
$$

**Theorem (Eaton and Gersovitz 1981).**

1. In equilibrium a claim that will be repudiated with probability one has the price $0$, so issuing it brings no funds. On an interval of admissible debt with continuous repayment values, all admissible $D\le\bar D$ are repaid in all states. Indifference at $\bar D$ in at least one state follows if $\bar D$ is interior to that interval; a binding exogenous cap need not give indifference. This is a risk-free debt ceiling, not a prohibition on all risky issuance: debt above it that is repaid in some states still has a positive price.
2. For the same set $Y$ of states and the same admissible debts, $\bar D$ is nondecreasing in any change that lowers the autarky value $v^{d}$ while leaving the value of repaying no lower. A mean-preserving spread of the endowment distribution lowers $v^{d}(y)=u(y)+\frac{\beta}{1-\beta}\mathbb{E}[u(y')]$ at every given $y$, because $u$ is concave; so it cannot lower the ceiling if it does not lower the value of repaying. That has to be checked: if $0$ is the only admissible holding, both values are the same. The ceiling need not rise strictly, for example if it is already the largest admissible debt.
3. Borrowing brings positive proceeds only if the debt $D>0$ is repaid with positive probability. In a state $y$ in which it is repaid, the value of continued access to credit without debt, used to smooth income fluctuations, exceeds the autarky value: $v^{c}(0,y)>v^{c}(-D,y)\ge v^{d}(y)$.

## Expansion

- Show that $v^{c}(-D,y)$ is strictly decreasing in $D$ where it is finite, and continuous there if the admissible debts form an interval; two debts that both exceed all available funds have the same value $-\infty$. So the admissible debts that are repaid in all states are those up to $\bar D$.
- Risk-neutral break-even pricing gives the price $\frac1{1+r}$ to debt up to the ceiling, a lower one to debt above it, and the price $0$ to positions defaulted with certainty. Such a position brings the borrower nothing, although lenders may hold it.
- Compare autarky and access values under the endowment change; concavity makes autarky worse under a mean-preserving spread, so the interval does not shrink if the value of repaying does not fall as well.

## Depends on

- [Sovereign default economy](sovereign-default-economy.md)

## Proof depends on

- [Sovereign default economy](sovereign-default-economy.md)

## Sources

- [Eaton and Gersovitz (1981), Debt with Potential Repudiation: Theoretical and Empirical Analysis, Review of Economic Studies 48(2), 289-309](https://doi.org/10.2307/2296886)
