# Kalai-Samet persistent retracts and persistent equilibria

Kalai and Samet define persistent retracts, minimal product sets of mixed strategies that absorb all nearby play through best replies, and show that every finite game has one and each contains a proper equilibrium.

**Setting.** Let $G$ be a finite normal-form game with players $N=\{1,\dots,n\}$, nonempty finite pure-strategy sets $S_i$, $S=\prod_iS_i$, payoffs $u_i:S\to\mathbb{R}$ extended multilinearly, $\Sigma_i=\Delta(S_i)$ and $\Sigma=\prod_i\Sigma_i$. For $\sigma\in\Sigma$ let $\operatorname{BR}_i(\sigma_{-i})\subseteq\Sigma_i$ be player $i$'s mixed best replies. A retract is a product $R=\prod_iR_i$ of nonempty closed convex sets $R_i\subseteq\Sigma_i$. It is absorbing if some neighborhood $U$ of $R$ in $\Sigma$ satisfies

$$
\operatorname{BR}_i(\sigma_{-i})\cap R_i\ne\emptyset\quad\text{for all }\sigma\in U\text{ and }i\in N.
$$

A persistent retract is an absorbing retract containing no other absorbing retract as a proper subset. A persistent equilibrium is a Nash equilibrium that belongs to some persistent retract.

**Theorem (Kalai–Samet 1984).** Every finite game has a persistent retract, and every persistent retract contains a proper equilibrium. In particular every finite game has a persistent equilibrium that is also proper.

## Expansion

- $\Sigma$ itself is absorbing; because best-reply regions are finitely many polyhedra, absorbing retracts can be reduced to minimal ones, giving existence of persistent retracts.
- Given a persistent retract $R$ with absorbing neighborhood $U$, run Myerson's fixed-point construction of $\varepsilon$-proper profiles within $U$, where best replies of each player meet $R_i$.
- Let $\varepsilon\to0$ to obtain a proper equilibrium in $R$; it is Nash, so it is a persistent equilibrium.

## Depends on

- [Proper equilibrium](proper-equilibrium.md)

## Proof depends on

- [Myerson's existence of proper equilibria](myerson-proper-equilibrium-existence.md)

## Sources

- [Kalai, E., and Samet, D. (1984). Persistent equilibria in strategic games. International Journal of Game Theory 13, 129-144](https://doi.org/10.1007/bf01769811)
