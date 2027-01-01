# Trading network with bilateral contracts

In a trading network, agents buy and sell through bilateral contracts naming a buyer, a seller and a price; an outcome is stable when no agent wants to drop contracts and no group wants to sign new contracts together.

**Model with prices.** The model of Hatfield, Kominers, Nichifor, Ostrovsky and Westkamp (2013), with a finite set of trades, contracts that attach a real price to a trade, and quasilinear utilities, in which the value $-\infty$ marks sets of trades that an agent cannot carry out, is on the page [Trading networks with transferable utility](../../stable-matching-mechanisms-and-incentives/stability-and-competitive-equilibrium-in-trading-networks/trading-networks-with-transferable-utility.md). Individual rationality, blocking and stability of an outcome in it are on the page [Stability and competitive equilibrium in trading networks](../../stable-matching-mechanisms-and-incentives/stability-and-competitive-equilibrium-in-trading-networks/stability-and-competitive-equilibrium-in-trading-networks.md).

**Definition (finite-contract variant).** Let $I$ be a finite set of agents and $X$ a finite set of contracts, each contract $x$ with a buyer $b(x)\in I$ and a seller $s(x)\in I$, $b(x)\neq s(x)$. For $Y\subseteq X$ let $Y_{i\to}=\{x\in Y:s(x)=i\}$, $Y_{\to i}=\{x\in Y:b(x)=i\}$ and $Y_i=Y_{i\to}\cup Y_{\to i}$. Each agent $i$ has a strict preference over the subsets of $X_i$, and $C_i(Y)$ is the subset of $Y_i$ that $i$ likes best. An outcome is a set $A\subseteq X$. It is stable if (individual rationality) $C_i(A)=A_i$ for every $i\in I$, and (no blocking set) there is no nonempty $Z\subseteq X$ with $Z\cap A=\emptyset$ such that $Z_i\subseteq C_i(Z\cup A)$ for every agent $i$ with $Z_i\neq\emptyset$. An agent may hold any number of contracts.

Two-sided matching with contracts is the special case in which every agent only buys or only sells. It is many-to-one when one side is unit-demand and can sign at most one contract per agent.

## Depends on

- [Trading networks with transferable utility](../../stable-matching-mechanisms-and-incentives/stability-and-competitive-equilibrium-in-trading-networks/trading-networks-with-transferable-utility.md)
- [Stability and competitive equilibrium in trading networks](../../stable-matching-mechanisms-and-incentives/stability-and-competitive-equilibrium-in-trading-networks/stability-and-competitive-equilibrium-in-trading-networks.md)

## Proof depends on

None.

## Sources

- [Hatfield, Kominers, Nichifor, Ostrovsky and Westkamp, Stability and Competitive Equilibrium in Trading Networks, Journal of Political Economy 121 (2013), 966-1005](https://doi.org/10.1086/673402)
