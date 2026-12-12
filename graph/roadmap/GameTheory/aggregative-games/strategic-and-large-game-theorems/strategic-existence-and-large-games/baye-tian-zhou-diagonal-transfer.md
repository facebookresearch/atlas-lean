# Baye-Tian-Zhou characterization via diagonal transfer conditions

Baye, Tian and Zhou obtain pure equilibrium existence without continuity or quasiconcavity of individual payoffs, using transfer conditions on the aggregate payoff function that sums all players' unilateral deviation payoffs.

**Setting.** Let $N=\{1,\dots,n\}$, let each $X_i$ be a nonempty compact convex subset of a Hausdorff topological vector space, $X=\prod_iX_i$, and $u_i:X\to\mathbb{R}$. Define $U:X\times X\to\mathbb{R}$ by

$$
U(x,y)=\sum_{i=1}^nu_i(y_i,x_{-i}),
$$

so that $x^\ast$ is a pure Nash equilibrium if and only if $U(x^\ast,y)\le U(x^\ast,x^\ast)$ for all $y\in X$. The function $U$ is diagonally transfer continuous in $x$ if whenever $U(x,y)>U(x,x)$ there are $y'\in X$ and a neighborhood $V$ of $x$ with $U(z,y')>U(z,z)$ for all $z\in V$. It is diagonally transfer quasiconcave in $y$ if for every finite set $\{y^1,\dots,y^m\}\subseteq X$ there is a set $\{x^1,\dots,x^m\}\subseteq X$ such that for every nonempty $J\subseteq\{1,\dots,m\}$ and every $x^0\in\operatorname{co}\{x^j:j\in J\}$ one has $\min_{j\in J}U(x^0,y^j)\le U(x^0,x^0)$.

**Theorem (Baye–Tian–Zhou 1993).** If $U$ is diagonally transfer continuous in $x$ and diagonally transfer quasiconcave in $y$, then the game has a pure-strategy Nash equilibrium.

The authors also characterize existence through related transfer conditions that are necessary as well as sufficient.

## Expansion

- Set $F(y)=\{x\in X:U(x,y)\le U(x,x)\}$; pure equilibria are exactly the points of $\bigcap_{y\in X}F(y)$.
- Diagonal transfer continuity shows $\bigcap_yF(y)=\bigcap_y\overline{F(y)}$, so it suffices to intersect closed sets.
- Diagonal transfer quasiconcavity makes the closed family a generalized KKM family, and the KKM–Fan lemma on the compact set $X$ gives a nonempty intersection.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Baye, M. R., Tian, G., and Zhou, J. (1993). Characterizations of the existence of equilibria in games with discontinuous and non-quasiconcave payoffs. Review of Economic Studies 60, 935-948](https://doi.org/10.2307/2298107)
