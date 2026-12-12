# Transferable-utility market game

A transferable-utility market game assigns to each coalition the largest total utility its members can reach by pooling and redistributing their endowments, when utility is quasilinear in a transferable numeraire.

**Setting.** A finite set $N=\{1,\dots,n\}$ of traders and $\ell$ commodities. Trader $i$ has endowment $a_i\in\mathbb{R}^{\ell}_{+}$ and a continuous concave utility $u_i:\mathbb{R}^{\ell}_{+}\to\mathbb{R}$; total utility is $u_i(x_i)+m_i$, where $m_i$ is a transferable numeraire that may be negative.

**Definition (Market game).** The market game is the coalitional game $v$ on $2^N$ with $v(\varnothing)=0$ and, for nonempty $S\subseteq N$,

$$
v(S)=\max\Big\{\sum_{i\in S}u_i(x_i):x_i\in\mathbb{R}^{\ell}_{+},\ \sum_{i\in S}x_i=\sum_{i\in S}a_i\Big\}.
$$

The maximum exists because the feasible set is compact and nonempty and the objective is continuous. A payoff vector $\pi\in\mathbb{R}^N$ is in the core if $\sum_{i\in N}\pi_i=v(N)$ and $\sum_{i\in S}\pi_i\ge v(S)$ for all $S\subseteq N$.

Every market game is totally balanced, so its core and the cores of all its subgames are nonempty; conversely every totally balanced game is a market game (Shapley and Shubik).

## Depends on

None.

## Proof depends on

None.

## Sources

- [Shapley and Shubik (1969), On market games, Journal of Economic Theory 1, 9-25](https://doi.org/10.1016/0022-0531(69)90008-8)
