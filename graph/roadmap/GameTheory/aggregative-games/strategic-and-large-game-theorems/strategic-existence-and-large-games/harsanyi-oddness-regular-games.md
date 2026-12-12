# Harsanyi's generic finiteness and oddness of equilibria

Harsanyi's oddness theorem states that for almost every finite normal-form game all Nash equilibria are regular, there are finitely many of them, and their number is odd.

**Setting.** Fix $n\ge1$ players with nonempty finite pure-strategy sets $S_1,\dots,S_n$ and $S=\prod_iS_i$. A game is a payoff vector $u=(u_i(s))_{i\le n,\,s\in S}\in\mathbb{R}^{n|S|}$, extended multilinearly to mixed profiles. For a Nash equilibrium $\sigma$ choose for each $i$ a pure strategy $c_i$ in the support of $\sigma_i$ and define $F$ on mixed-profile coordinates by $F_{is_i}(\sigma)=\sigma_i(s_i)\bigl(u_i(s_i,\sigma_{-i})-u_i(c_i,\sigma_{-i})\bigr)$ for $s_i\ne c_i$ and $F_{ic_i}(\sigma)=\sum_{s_i\in S_i}\sigma_i(s_i)-1$. The equilibrium $\sigma$ is regular if the Jacobian of $F$ at $\sigma$ is nonsingular; this does not depend on the choice of the $c_i$.

**Theorem (Harsanyi 1973).** There is a closed set $E\subset\mathbb{R}^{n|S|}$ of Lebesgue measure zero such that for every $u\notin E$ every Nash equilibrium of $u$ is regular, the set $\operatorname{NE}(u)$ is finite, and

$$
|\operatorname{NE}(u)|\in\{1,3,5,\dots\}.
$$

## Expansion

- Write equilibria with a given support as zeros of a polynomial system in the mixed strategies; a parametric transversality (Sard) argument in the payoff parameters shows that outside a closed null set all zeros are regular, hence isolated, hence finitely many.
- Embed the game in a one-parameter family of perturbed games starting at a game with a unique, easily computed equilibrium, such that for generic data the solution set is a compact one-dimensional manifold with boundary.
- One path starts at the initial equilibrium and ends at an equilibrium of $u$; every other path has both ends at equilibria of $u$, so the equilibria pair up except for one and their number is odd.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Harsanyi, J. C. (1973). Oddness of the number of equilibrium points: a new proof. International Journal of Game Theory 2, 235-250](https://doi.org/10.1007/bf01737572)
