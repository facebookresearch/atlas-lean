# Costly State Verification and Banking Models

This page fixes the models used by the costly state verification and bank-run theorems in this folder.

**Costly state verification.** A borrower holds a project whose return $x$ is a random variable with values in an interval $X=[\underline{x},\overline{x}]$ and a positive density on $X$. The borrower observes $x$ privately; the lender can observe it only by paying a verification cost $c\gt 0$, which the lender bears. After the return is realized the borrower announces a state $\hat{x}$. A deterministic contract is a pair $(S,R)$ consisting of a measurable verification set $S\subseteq X$, on which announcements are verified, and a repayment function $R\colon X\to\mathbb{R}$, giving the payment from borrower to lender: if $\hat{x}\in S$ the state is verified and the payment is $R(x)$ evaluated at the verified true state $x$, and if $\hat{x}\notin S$ the payment is $R(\hat{x})$. The contract satisfies limited liability if $R(x)\le x$ for every $x\in X$, and it is incentive compatible if truthful announcement is optimal for the borrower in every state. The lender is risk neutral; the borrower is risk neutral or risk averse, with an increasing concave utility $u$ of the residual return $x-R(x)$. Given the lender's required expected return $K$, the contracting program chooses an incentive-compatible contract with limited liability to maximize the borrower's expected payoff $\mathbb{E}[u(x-R(x))]$ subject to the lender's participation constraint

$$
\mathbb{E}\bigl[R(x)-c\,\mathbf{1}_S(x)\bigr]\ge K.
$$

A debt contract with face value $D$ is a contract with $S=\{x\in X:x < D\}$ and $R(x)=D$ for every $x\ge D$; the borrower repays the fixed amount $D$ when able and is verified exactly in the default states.

**Diamond–Dybvig economy.** There are three dates $T=0,1,2$ and a continuum of ex ante identical agents of total mass one, each endowed with one unit of a single good at $T=0$. A productive technology turns one unit invested at $T=0$ into $R > 1$ units at $T=2$, or into one unit if it is interrupted at $T=1$. At $T=1$ each agent privately learns a type: with probability $t\in(0,1)$ the agent is of type 1, with utility $u(c_1)$, and otherwise of type 2, with utility $\rho\,u(c_1+c_2)$, where $c_T$ is consumption at date $T$ and $R^{-1} < \rho\le 1$. The utility function $u$ is twice continuously differentiable, increasing and strictly concave, satisfies the Inada conditions, and has relative risk aversion $-c\,u''(c)/u'(c) > 1$ everywhere. By the law of large numbers the fraction of type 1 agents equals $t$. In the version with aggregate uncertainty, $t$ is itself a random variable with a nondegenerate distribution on $(0,1)$, realized at $T=1$ and not publicly observed; the full-information optimal allocation is then state contingent, $(c^{1*}(t),c^{2*}(t))$, where $c^{1*}(t)$ is the date-1 consumption of type 1 agents and $c^{2*}(t)$ the date-2 consumption of type 2 agents.

**Demand-deposit contract.** A bank collects the endowments at $T=0$ and invests them. A demand-deposit contract promises each depositor who withdraws at $T=1$ a fixed amount $r_1$ per unit deposited, served in the order of arrival (the sequential service constraint) while assets last; the remaining assets are divided equally at $T=2$ among the depositors who did not withdraw. If $f$ is the fraction of deposits withdrawn at $T=1$ and $f_j$ is the fraction withdrawn before depositor $j$, the date-1 and date-2 payoffs per unit are

$$
V_1(f_j,r_1)=\begin{cases}r_1,& f_j < r_1^{-1},\\ 0,& f_j\ge r_1^{-1},\end{cases}\qquad V_2(f,r_1)=\max\Bigl\{\frac{R(1-r_1 f)}{1-f},0\Bigr\}.
$$

Here $V_2$ is given by the displayed formula for $f\lt 1$, and $V_2(1,r_1):=0$ because no depositor remains at $T=2$. Depositors choose when to withdraw, which defines a game; its Nash equilibria are the equilibria of the banking model. A bank run is an equilibrium in which type 2 depositors withdraw at $T=1$. Suspension of convertibility at $\hat{f}$ means that the bank serves no further withdrawals at $T=1$ once the fraction $\hat{f}$ of deposits has been withdrawn. Deposit insurance means that a government guarantees the promised payments and finances them with a tax $\tau(f)$ on date-1 withdrawals, set after the realized fraction $f$ of withdrawals is known; unlike the bank, the government is not bound by sequential service.

## Depends on

- [Expected Utility Representation](../../../choice-and-utility/von-neumann-morgenstern-expected-utility-theorem/exists-is-expected-utility-representatio-2-2.md)

## Sources

- Robert M. Townsend, "Optimal contracts and competitive markets with costly state verification", *Journal of Economic Theory* 21(2):265–293, 1979, [doi:10.1016/0022-0531(79)90031-0](https://doi.org/10.1016/0022-0531(79)90031-0).
- Douglas W. Diamond and Philip H. Dybvig, "Bank Runs, Deposit Insurance, and Liquidity", *Journal of Political Economy* 91(3):401–419, 1983, [doi:10.1086/261155](https://doi.org/10.1086/261155).
