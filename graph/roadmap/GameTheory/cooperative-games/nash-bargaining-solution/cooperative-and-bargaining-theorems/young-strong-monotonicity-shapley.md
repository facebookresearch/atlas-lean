# Young's strong monotonicity characterization of the Shapley value

Young showed that the Shapley value is the only efficient, symmetric value under which a player's payoff weakly increases whenever all of her marginal contributions weakly increase; additivity is not assumed.

**Setting.** Fix a finite player set $N$ with $n=|N|\ge 1$ and let $G^N$ be the space of TU games $v:2^N\to\mathbb{R}$, $v(\emptyset)=0$. A value is a map $\varphi:G^N\to\mathbb{R}^N$. It is efficient if $\sum_{i\in N}\varphi_i(v)=v(N)$; symmetric if $\varphi_i(v)=\varphi_j(v)$ whenever $v(S\cup\{i\})=v(S\cup\{j\})$ for all $S\subseteq N\setminus\{i,j\}$; and strongly monotone if, for all $v,w$ and $i$,

$$
v(S\cup\{i\})-v(S)\ge w(S\cup\{i\})-w(S)\ \ \forall S\subseteq N\setminus\{i\}\ \Longrightarrow\ \varphi_i(v)\ge\varphi_i(w).
$$

The Shapley value is $\mathrm{Sh}_i(v)=\sum_{S\subseteq N\setminus\{i\}}\frac{|S|!\,(n-|S|-1)!}{n!}\bigl(v(S\cup\{i\})-v(S)\bigr)$.

**Theorem (Young 1985).** The Shapley value is the unique value on $G^N$ that is efficient, symmetric and strongly monotone.

**Conventions.** Strong monotonicity implies that $\varphi_i(v)$ depends only on player $i$'s marginal contribution vector. The case $n=1$ is immediate from efficiency.

## Depends on

None.

## Proof depends on

None.

## Expansion

- The Shapley value is efficient, symmetric and a nonnegative combination of marginal contributions, hence strongly monotone.
- Write $v=\sum_{T\ne\emptyset}c_T u_T$ in the unanimity basis and induct on the number of nonzero coefficients; for zero games symmetry and efficiency give $\varphi=0$.
- Players outside the intersection of the active carriers have the same marginal contributions as in a game with one fewer term, so $\varphi_i=\mathrm{Sh}_i$ by induction; players inside are symmetric, and efficiency fixes their common payoff.

## Sources

- Young, H. P. (1985). Monotonic solutions of cooperative games. International Journal of Game Theory 14, 65-72. [doi:10.1007/bf01769885](https://doi.org/10.1007/bf01769885)
