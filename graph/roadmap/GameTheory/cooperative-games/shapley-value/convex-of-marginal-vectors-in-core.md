# A game whose marginal vectors are all core allocations is convex

Let $N$ be a finite nonempty set of players and let $v$ be a cooperative game with transferable utility on $N$, so that $v(\emptyset) = 0$. For an order $\sigma$ let $m_i^\sigma(v)=v(P_i\cup\{i\})-v(P_i)$, where $P_i$ is the set of players preceding $i$. If, for every order of arrival $\sigma$, the marginal vector $m^\sigma(v)$ is a core allocation of $v$, then $v$ is convex: $v(S) + v(T) \le v(S \cup T) + v(S \cap T)$ for all coalitions $S, T \subseteq N$.

## Proof sketch

Fix coalitions $S$ and $T$, and take an order of arrival that lists first the players of $S \cap T$, then those of $T \setminus S$, then those of $S \setminus T$, then the remaining players; let $m$ be its marginal vector. The marginal contributions telescope: the players of $S \cap T$ receive $v(S \cap T)$ in total, since $v(\emptyset) = 0$, and the players of $S \setminus T$, who arrive right after all of $T$, receive $v(S \cup T) - v(T)$ in total. The core inequality for $S$ then gives $v(S) \le \sum_{i \in S} m_i = v(S \cap T) + v(S \cup T) - v(T)$.

## Expansion

Statement prerequisites:

- [Cooperative game with transferable utility](coop-game.md)
- [Core allocation](../bondareva-shapley-theorem/is-core-allocation.md)

## Sources

- [Hans Peters, *Game Theory: A Multi-Leveled Approach*](https://doi.org/10.1007/978-3-662-46950-7_18), 2nd ed., Springer (2015), chapter 18, §18.2, Definition 18.4 and the proof of Theorem 18.6(b), pp. 329–331.
- ATLAS: [the marginal vector of an arrival order](https://github.com/facebookresearch/atlas-lean/blob/19bf65ce03dd92444fff0452f792f32bfa6f1145/MathlibExt/GameTheory/ShapleyRandomOrder.lean#L308-L310); [the supermodularity condition on worths](https://github.com/facebookresearch/atlas-lean/blob/19bf65ce03dd92444fff0452f792f32bfa6f1145/MathlibExt/GameTheory/ConvexGame.lean#L61-L62).
