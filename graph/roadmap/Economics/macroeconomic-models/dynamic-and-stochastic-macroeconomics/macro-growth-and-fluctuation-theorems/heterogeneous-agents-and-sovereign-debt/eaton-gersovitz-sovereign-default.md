# Eaton-Gersovitz debt ceiling with repudiation

When permanent exclusion from credit markets is the only penalty for repudiation, risk-neutral lenders supply credit up to a ceiling at which the borrower is indifferent between repaying and defaulting, and the ceiling rises with the cost of autarky.

**Setting.** Take the [Sovereign default economy](sovereign-default-economy.md) with permanent exclusion ($\theta=0$), no output loss beyond exclusion ($h(y)=y$), and i.i.d. endowments. Debt is $D=-B\ge0$. The debt ceiling is

$$
\bar D=\sup\left\{D\ge0:\ v^{c}(-D,y)\ge v^{d}(y)\text{ for all }y\in Y\right\}.
$$

**Theorem (Eaton and Gersovitz 1981).**

1. In equilibrium lenders never hold claims that will be repudiated with probability one, and, on an interval of admissible debt with continuous repayment values, all admissible $D\le\bar D$ are repaid in all states. Indifference at $\bar D$ in at least one state follows if $\bar D$ is interior to that interval; a binding exogenous cap need not give indifference. This is a risk-free debt ceiling, not a prohibition on all risky issuance.
2. $\bar D$ is nondecreasing in any change that lowers the autarky value $v^{d}$ while leaving the value of market access no lower, such as a mean-preserving spread of the endowment distribution under concave $u$ in the Eaton-Gersovitz specification.
3. Positive borrowing occurs only if the value of continued access to credit, used to smooth income fluctuations, exceeds the autarky value.

## Expansion

- Show $v^{c}(-D,y)$ is strictly decreasing and continuous in $D$, so the set of sustainable debt levels is an interval $[0,\bar D]$.
- Risk-neutral break-even pricing implies zero lending on positions defaulted with certainty, so credit is rationed at the ceiling.
- Compare autarky and access values under the endowment change; concavity makes autarky worse under a mean-preserving spread, enlarging the interval.

## Depends on

- [Sovereign default economy](sovereign-default-economy.md)

## Proof depends on

- [Sovereign default economy](sovereign-default-economy.md)

## Sources

- [Eaton and Gersovitz (1981), Debt with Potential Repudiation: Theoretical and Empirical Analysis, Review of Economic Studies 48(2), 289-309](https://doi.org/10.2307/2296886)
