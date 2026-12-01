# Bank investment with a maturity mismatch

There are dates $t = 0, 1, 2$. A risk-neutral banking entrepreneur with limited liability and wealth $A > 0$ chooses at date $0$ an investment scale $i$ under constant returns to scale. At date $1$ a safe cash flow $\pi i$ accrues. With probability $\alpha$ the project is intact and yields $\rho_1 i$ at date $1$, of which $\rho_0 i$ is pledgeable to investors; with probability $1 - \alpha$ a crisis occurs, which hits all banks together, and the project yields a date-$2$ payoff $\rho_1 j$, of which $\rho_0 j$ is pledgeable, only if it is continued at a scale $j \le i$ financed at date $1$. The gross interest rate is $1$ between dates $0$ and $1$, and between dates $1$ and $2$ it is $1$ without a crisis and $R \le 1$ in a crisis.

Short-term debt due at date $1$ is state contingent: it is $\pi i$ without a crisis, which is optimal, and $d i$ with $d \le \pi$ in a crisis; $x = \pi - d$ is the bank's liquidity ratio. In a crisis the bank refinances against its pledgeable date-$2$ income, so the continuation scale satisfies $j \le (\pi - d) i + \rho_0 j/R$, and outside investors at date $0$ lend $i - A = \alpha(\pi i + \rho_0 i) + (1 - \alpha) d i$. Parameters satisfy $\rho_1 > 1 - \pi + 1 - \alpha$ and $\alpha + \pi < 1$.

## Depends on

No page of this wiki. The definition uses only standard objects: linear budget and refinancing constraints.

## Proof depends on

None: this page is a definition and has no proof.

## Sources

- E. Farhi and J. Tirole, "Collective Moral Hazard, Maturity Mismatch, and Systemic Bailouts", *American Economic Review* 102(1):60–93, 2012, [doi:10.1257/aer.102.1.60](https://doi.org/10.1257/aer.102.1.60), Section I.A, with Assumptions 1 and 2; locators refer to the authors’ manuscript of February 2011 marked as forthcoming in the journal.
