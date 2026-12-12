# Gale existence condition for the linear exchange model

In an exchange economy where every trader has a linear utility, Gale proved that irreducibility, a connectivity condition linking what traders want to what others own, guarantees a competitive equilibrium with positive prices and unique equilibrium utility levels.

**Setting.** There are traders $i=1,\dots,N$ and goods $j=1,\dots,M$. Trader $i$ has utility $u_i(x)=\sum_ja_{ij}x_j$ with $a_{ij}\ge 0$, and endowment $w_i\in\mathbb{R}^M_+$. Every good is desired by some trader and owned by some trader. An equilibrium is $p\in\mathbb{R}^M_+\setminus\{0\}$ and bundles $x_i\ge 0$ such that each $x_i$ maximizes $u_i$ on $\{x\ge 0:p\cdot x\le p\cdot w_i\}$ and $\sum_ix_i=\sum_iw_i$. The economy is irreducible if for every nonempty proper subset $J$ of traders there are $i\in J$, $k\notin J$ and a good $j$ with

$$
a_{ij}>0\quad\text{and}\quad w_{kj}>0,
$$

that is, the graph with an edge $i\to k$ whenever $i$ desires a good $k$ owns is strongly connected.

**Theorem (Gale 1957, 1976).** An irreducible linear exchange economy has an equilibrium, every equilibrium price vector satisfies $p\gg 0$, and all equilibria give each trader the same utility level.

**Remarks.** Gale (1976) also characterizes existence without irreducibility by a condition on self-sufficient groups of traders.

## Expansion

- Show positivity of equilibrium prices: a good with zero price that some trader desires would create unbounded demand.
- Use irreducibility to show every trader has positive income at any candidate equilibrium price $p\gg 0$, so demands are well defined.
- Obtain existence by a fixed-point or convex-programming argument on normalized prices, using that aggregate demand is upper hemicontinuous with convex values.
- Derive uniqueness of utilities from convexity of the equilibrium set in suitable variables.

## Depends on

None.

## Proof depends on

None.

## Sources

- Gale, D. (1976). [The linear exchange model, *Journal of Mathematical Economics* 3, 205-209](https://doi.org/10.1016/0304-4068(76)90029-x).
