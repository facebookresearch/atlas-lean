# Stochastic discount factor

A random variable that prices every traded payoff by expectation: the price of a payoff equals the expected product of the payoff and the discount factor. The law of one price is compatible with such a factor, and absence of arbitrage is tied to a strictly positive one.

**Setting.** Let $(\Omega,\mathcal{F},P)$ be a probability space, let $X\subseteq L^2(P)$ be a linear space of date-one payoffs, and let $\pi:X\to\mathbb{R}$ be a linear price functional (the law of one price).

**Definition (Stochastic discount factor).** A random variable $m\in L^2(P)$ is a stochastic discount factor for $(X,\pi)$ if

$$
\pi(x)=E[m\,x]\qquad\text{for every }x\in X.
$$

It is strictly positive if $m>0$ almost surely. Every gross return $R\in X$ with $\pi(R)=1$ then satisfies $E[mR]=1$; if the riskless payoff $1$ lies in $X$ with $\pi(1)>0$, the riskless gross return is $R_f=1/\pi(1)$ and $E[m]=1/R_f$.

**Conventions.** In a multi-period economy the one-period factor $m_{t,t+1}$ prices conditionally: $\pi_t(x)=E[m_{t,t+1}x\mid\mathcal{F}_t]$. A discount factor need not be unique or positive. When $\Omega$ is finite and every state has positive probability, a strictly positive discount factor exists if and only if there is no arbitrage, that is, no $x\in X$ with $x\ge0$, $x\ne0$ and $\pi(x)\le0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Black, Capital market equilibrium with restricted borrowing (1972)](https://doi.org/10.1086/295472)
- [Roll, A critique of the asset pricing theory's tests Part I (1977)](https://doi.org/10.1016/0304-405x(77)90009-5)
