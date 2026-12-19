# Galeotti–Goyal–Jackson–Vega-Redondo–Yariv network games

When players know only their own degree and neighbours' degrees are independent draws, symmetric equilibria of binary-action network games are monotone in degree: nondecreasing under strategic complements and nonincreasing under strategic substitutes.

**Setting.** Degrees are drawn from a distribution $P$ on $\{1,\dots,\bar k\}$ with mean $\langle d\rangle$; each neighbour's degree is an independent draw from $\tilde P(d)=dP(d)/\langle d\rangle$, independent of the player's own degree. A player of degree $k$ chooses $x\in\{0,1\}$ and receives $u(x,a)$, where $a$ is the number of neighbours choosing $1$. Let $\Delta(a)=u(1,a)-u(0,a)$. A symmetric strategy is $\sigma:\{1,\dots,\bar k\}\to[0,1]$, the probability of action $1$ by degree, and then each neighbour independently plays $1$ with probability $p_\sigma=\sum_d\tilde P(d)\sigma(d)$, so $a\sim\mathrm{Bin}(k,p_\sigma)$.

**Theorem (Galeotti, Goyal, Jackson, Vega-Redondo and Yariv 2010).**

1. A symmetric Bayes–Nash equilibrium exists.
2. If $\Delta$ is strictly increasing (strategic complements), then in every symmetric equilibrium with $0<p_\sigma<1$ the strategy $\sigma$ is nondecreasing in degree on the support of $P$, and there is a symmetric equilibrium that is nondecreasing in degree.
3. If $\Delta$ is strictly decreasing (strategic substitutes), the same statements hold with nonincreasing in place of nondecreasing.

## Expansion

- The expected gain of a degree-$k$ player is $g_k(p)=\mathbb E[\Delta(a)]$ with $a\sim\mathrm{Bin}(k,p)$; existence follows from a fixed point of $p\mapsto\sum_d\tilde P(d)\,\mathrm{BR}_d(p)$ on $[0,1]$ via Kakutani's theorem.
- For $0<p<1$, $\mathrm{Bin}(k+1,p)$ strictly first-order dominates $\mathrm{Bin}(k,p)$, so $g_{k+1}(p)>g_k(p)$ under complements and $g_{k+1}(p)<g_k(p)$ under substitutes.
- Monotone gains imply that any player who weakly prefers action $1$ forces strict preference for higher (complements) or lower (substitutes) degrees.

## Depends on

None.

## Proof depends on

None.

## Sources

- Galeotti, A., Goyal, S., Jackson, M. O., Vega-Redondo, F. and Yariv, L. (2010). Network games. Review of Economic Studies 77(1), 218–244. [doi:10.1111/j.1467-937x.2009.00570.x](https://doi.org/10.1111/j.1467-937x.2009.00570.x)
