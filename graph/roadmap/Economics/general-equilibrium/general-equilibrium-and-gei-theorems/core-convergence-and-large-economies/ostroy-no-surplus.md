# Ostroy no-surplus characterization of perfect competition

Ostroy characterized perfect competition by the no-surplus condition: an equilibrium is perfectly competitive when each trader receives exactly its marginal product, so its departure leaves the others no better or worse off.

**Setting.** Let $v$ be the transferable-utility market game of traders $N=\{1,\dots,n\}$ with endowments $a_i$ and continuous concave utilities $u_i$. A Walrasian equilibrium is a price $p\in\mathbb{R}^{\ell}_{+}$ and bundles $x_i$ with $\sum_i x_i=\sum_i a_i$ and $x_i\in\arg\max_{z\in\mathbb{R}^{\ell}_{+}}\{u_i(z)-p\cdot z\}$; its payoffs are $\pi_i=u_i(x_i)-p\cdot(x_i-a_i)$. The marginal product of $i$ is

$$
MP_i=v(N)-v(N\setminus\{i\}).
$$

A payoff vector $\pi$ with $\sum_i\pi_i=v(N)$ satisfies no-surplus if $\sum_{j\neq i}\pi_j=v(N\setminus\{i\})$ for every $i$: when $i$ leaves, the others can exactly reproduce their payoffs and nothing more.

**Theorem (Ostroy 1980).** For a Walrasian payoff vector $\pi$ the following are equivalent:

- $\pi$ satisfies no-surplus;
- $\pi_i=MP_i$ for every $i$, so each trader receives its marginal product;
- $\sum_{i\in N}MP_i=v(N)$.

In that case the core of $v$ is the single point $(MP_i)_{i\in N}$, and the Walrasian payoff is unique.

Every core payoff satisfies $\pi_i\le MP_i$, because $\sum_{j\neq i}\pi_j\ge v(N\setminus\{i\})$. Perfect competition is the case where this bound is attained by all traders at once.

## Depends on

[Transferable-utility market game](transferable-utility-market-game.md)

## Proof depends on

None.

## Sources

- [Ostroy (1980), The no-surplus condition as a characterization of perfectly competitive equilibrium, Journal of Economic Theory 22, 183-207](https://doi.org/10.1016/0022-0531(80)90039-3)
