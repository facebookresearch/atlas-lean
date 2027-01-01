# Quasilinear utility in a trading network

In a [trading network](trading-networks-with-transferable-utility.md) with valuations $u_i$, let $Y$ be a finite set of [contracts](feasible-sets-of-contracts-in-a-trading-network.md) and let $\tau(Y)$ be the set of its trades. The utility of agent $i$ for $Y$ is

$$
U_i(Y) = u_i(\tau(Y)) + \sum_{(\omega, p_\omega) \in Y_{i \to}} p_\omega - \sum_{(\omega, p_\omega) \in Y_{\to i}} p_\omega,
$$

where $Y_{i \to}$ is the set of contracts of $Y$ in which $i$ is the seller of the trade, and $Y_{\to i}$ the set of those in which $i$ is the buyer. The utility is $-\infty$ if $u_i(\tau(Y)) = -\infty$, and a real number otherwise. The model uses it for feasible $Y$. The formula does not require this.

## Sources

- John William Hatfield, Scott Duke Kominers, Alexandru Nichifor, Michael Ostrovsky and Alexander Westkamp, "Stability and Competitive Equilibrium in Trading Networks", Journal of Political Economy 121(5) (2013), 966–1005, as numbered in the authors' manuscript, Section 2 and Section 2.1. <https://doi.org/10.1086/673402>
