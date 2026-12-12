# Shapley-Shubik equivalence of market games and totally balanced games

Shapley and Shubik showed that the TU games arising from exchange markets with concave utilities are exactly the totally balanced games, so every market game and each of its subgames has a nonempty core.

**Setting.** A TU market consists of a finite trader set $N$, a commodity space $\mathbb{R}^m_{\ge 0}$, endowments $\omega^i\in\mathbb{R}^m_{\ge 0}$ and continuous concave utilities $u_i:\mathbb{R}^m_{\ge 0}\to\mathbb{R}$. Its market game is

$$
v(S)=\max\Bigl\{\sum_{i\in S}u_i(x^i):x^i\in\mathbb{R}^m_{\ge 0},\ \sum_{i\in S}x^i=\sum_{i\in S}\omega^i\Bigr\},\qquad v(\emptyset)=0 .
$$

A TU game is balanced if $\sum_{S}\lambda_Sv(S)\le v(N)$ for all nonnegative weights $(\lambda_S)_{\emptyset\ne S\subseteq N}$ with $\sum_{S\ni i}\lambda_S=1$ for every $i$, and totally balanced if every subgame $(T,v|_T)$, $\emptyset\ne T\subseteq N$, is balanced.

**Theorem (Shapley and Shubik 1969).** A TU game is a market game if and only if it is totally balanced. In particular every market game, and every subgame of one, has a nonempty core.

## Depends on

None.

## Proof depends on

- [Bondareva-Shapley theorem](../../bondareva-shapley-theorem/bondareva-shapley.md)

## Expansion

- Market games are totally balanced: given balancing weights on subsets of $T$, average optimal coalitional allocations with those weights; concavity of utilities makes the averaged allocation feasible for $T$ with at least the weighted worth.
- Nonempty cores then follow from the Bondareva-Shapley theorem applied to each subgame.
- Conversely, a totally balanced game equals the minimum of the additive games given by its core-type supporting vectors on subcoalitions; build a market with one commodity per player, endowments the unit vectors, and a common concave piecewise linear utility realizing that minimum.

## Sources

- Shapley, L. S., and Shubik, M. (1969). On market games. Journal of Economic Theory 1, 9-25. [doi:10.1016/0022-0531(69)90008-8](https://doi.org/10.1016/0022-0531(69)90008-8)
