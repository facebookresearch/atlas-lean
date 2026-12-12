# Gross substitutes valuation

A valuation over bundles of indivisible items satisfies gross substitutes when raising the prices of some items never leads the buyer to drop an item whose price did not change.

**Setting.** Let $\Omega$ be a finite nonempty set of indivisible items. A valuation is a function $v:2^{\Omega}\to\mathbb{R}$ with $v(\emptyset)=0$; no monotonicity is assumed. Utility is quasilinear in money: at a price vector $p\in\mathbb{R}^{\Omega}$ a bundle $S\subseteq\Omega$ gives payoff $v(S)-\sum_{j\in S}p_j$. The demand correspondence is

$$
D_v(p)=\arg\max_{S\subseteq\Omega}\Big(v(S)-\sum_{j\in S}p_j\Big),
$$

which is nonempty for every $p$ because $\Omega$ is finite.

**Definition (Gross substitutes, Kelso and Crawford 1982).** The valuation $v$ satisfies gross substitutes if, for all $p,q\in\mathbb{R}^{\Omega}$ with $p_j\le q_j$ for every $j\in\Omega$ and every $S\in D_v(p)$, there is $T\in D_v(q)$ with

$$
\{j\in S : q_j=p_j\}\subseteq T.
$$

**Conventions.** Items whose price strictly rises may be dropped; only items with unchanged prices must be kept. For $p=q$ the condition holds with $T=S$. Additive and unit-demand valuations satisfy gross substitutes. In the labor-market reading, items are workers, the buyer is a firm, and prices are salaries.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Kelso and Crawford, Job Matching, Coalition Formation, and Gross Substitutes, Econometrica 50 (1982), 1483](https://doi.org/10.2307/1913392)
