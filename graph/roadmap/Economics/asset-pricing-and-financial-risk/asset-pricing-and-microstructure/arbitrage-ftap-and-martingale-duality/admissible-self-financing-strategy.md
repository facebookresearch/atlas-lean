# Admissible self-financing trading strategy

A predictable trading strategy whose cumulative gains from trading discounted assets stay above a fixed constant, which rules out doubling strategies. Self-financing is built in: discounted wealth changes only through gains from trade.

**Setting.** Let $(\Omega,\mathcal{F},(\mathcal{F}_t)_{0\le t\le T},P)$ satisfy the usual conditions, $T>0$, and let $S$ be an $\mathbb{R}^d$-valued semimartingale of prices discounted by a strictly positive numeraire. Let $L(S)$ be the set of $\mathbb{R}^d$-valued predictable processes integrable with respect to $S$ in the sense of vector stochastic integration.

**Definition (Admissible strategy).** A self-financing strategy with initial capital $x\in\mathbb{R}$ is a pair $(x,H)$ with $H\in L(S)$; its discounted wealth is

$$
X^{x,H}_t=x+(H\cdot S)_t=x+\int_0^t H_u\,dS_u,\qquad 0\le t\le T,
$$

the numeraire holding being determined by the budget identity. For $a\ge0$ the integrand $H$ is $a$-admissible if $(H\cdot S)_t\ge-a$ for all $t\in[0,T]$ almost surely, and admissible if it is $a$-admissible for some $a\ge0$.

**Conventions.** The lower bound is a deterministic constant, uniform in $t$ and $\omega$; $(H\cdot S)_0=0$. The admissible integrands form a convex cone.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Harrison and Pliska, Martingales and stochastic integrals in the theory of continuous trading (1981)](https://doi.org/10.1016/0304-4149(81)90026-0)
- [Delbaen and Schachermayer, The fundamental theorem of asset pricing for unbounded stochastic processes (1998)](https://doi.org/10.1007/s002080050220)
