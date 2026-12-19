# Trading network with bilateral contracts

In a trading network, agents buy and sell through bilateral contracts naming a buyer, a seller and a price; an outcome is stable when no agent wants to drop contracts and no group wants to sign new contracts together.

**Setting.** Let $I$ be a finite set of agents and $\Omega$ a finite set of trades. Each trade $\omega$ has a buyer $b(\omega)\in I$ and a seller $s(\omega)\in I$ with $b(\omega)\neq s(\omega)$. A contract is a pair $x=(\omega,p)$ with $p\in\mathbb{R}$ the price paid by the buyer to the seller; write $\tau(x)=\omega$, $p(x)=p$, $b(x)=b(\omega)$, $s(x)=s(\omega)$, and $X=\Omega\times\mathbb{R}$. For $Y\subseteq X$ let $Y_{i\to}=\{x\in Y:s(x)=i\}$, $Y_{\to i}=\{x\in Y:b(x)=i\}$ and $Y_i=Y_{i\to}\cup Y_{\to i}$. A set $Y\subseteq X$ is feasible if no trade appears in it at two different prices.

**Definition (Trading network and stability, Hatfield, Kominers, Nichifor, Ostrovsky and Westkamp 2013).** Agent $i$ has a valuation $u_i$ on sets of trades involving $i$, with values in $\mathbb{R}\cup\{-\infty\}$ and $u_i(\emptyset)\in\mathbb{R}$, and for feasible $Y\subseteq X_i$ the quasilinear utility

$$
U_i(Y)=u_i(\tau(Y))+\sum_{x\in Y_{i\to}}p(x)-\sum_{x\in Y_{\to i}}p(x).
$$

For finite $Y$ the choice correspondence $C_i(Y)$ is the set of maximizers of $U_i(Z)$ over feasible $Z\subseteq Y_i$. An outcome is a finite feasible set $A\subseteq X$. It is stable if (individual rationality) $A_i\in C_i(A)$ for every $i\in I$, and (no blocking set) there is no nonempty finite feasible $Z\subseteq X$ with $Z\cap A=\emptyset$ such that for every agent $i$ with $Z_i\neq\emptyset$ and every $Y\in C_i(Z\cup A)$ we have $Z_i\subseteq Y$.

**Finite-contract variant.** Replace $X$ by a finite set of contracts, each with a buyer and a seller, and utilities by strict preferences over subsets of $X_i$ with choice functions $C_i$; stability is defined by the same two conditions. Two-sided matching with contracts is the special case in which every agent only buys or only sells. It is many-to-one when one side is unit-demand and can sign at most one contract per agent.

**Conventions.** The value $-\infty$ encodes technologically infeasible sets of trades. An agent may hold any number of contracts.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Hatfield, Kominers, Nichifor, Ostrovsky and Westkamp, Stability and Competitive Equilibrium in Trading Networks, Journal of Political Economy 121 (2013), 966-1005](https://doi.org/10.1086/673402)
