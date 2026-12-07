# A game is convex exactly when its core equals its Weber set

Let $N$ be a finite nonempty set of players and let $v$ be a cooperative game with transferable utility on $N$, so that $v(\emptyset) = 0$. Then $v$ is convex, that is, $v(S) + v(T) \le v(S \cup T) + v(S \cap T)$ for all coalitions $S, T \subseteq N$, if and only if the set of core allocations of $v$ equals the Weber set $W(v)$.

## Proof sketch

Suppose that $v$ is convex. Then the marginal contribution of a player to a coalition not containing it does not decrease as the coalition grows, so for every order of arrival $\sigma$ and every coalition $S = \{i_1, \dots, i_s\}$ listed in arrival order, $v(\{i_1, \dots, i_k\}) - v(\{i_1, \dots, i_{k-1}\}) \le m^\sigma_{i_k}(v)$; summing over $k$ gives $v(S) \le \sum_{i \in S} m^\sigma_i(v)$, and the marginal contributions of all players add up to $v(N)$. Thus every marginal vector is a core allocation. The set of core allocations is convex, being cut out by one linear equation and finitely many linear inequalities, so it contains $W(v)$; the reverse inclusion holds for every game. Conversely, if the two sets are equal, then every marginal vector, which lies in $W(v)$, is a core allocation, and $v$ is convex.

## Depends on

- [Cooperative game with transferable utility](coop-game.md)
- [Weber set](weber-set.md)
- [Core allocation](../bondareva-shapley-theorem/is-core-allocation.md)

## Proof depends on

- [The core is contained in the Weber set](core-subset-weber-set.md)
- [A game whose marginal vectors are all core allocations is convex](convex-of-marginal-vectors-in-core.md)

## Sources

- [Hans Peters, *Game Theory: A Multi-Leveled Approach*](https://doi.org/10.1007/978-3-662-46950-7_18), 2nd ed., Springer (2015), chapter 18, §18.2, Lemma 18.5 and Theorem 18.6, pp. 329–331.
- ATLAS: [the supermodularity condition on worths](https://github.com/facebookresearch/atlas-lean/blob/19bf65ce03dd92444fff0452f792f32bfa6f1145/MathlibExt/GameTheory/ConvexGame.lean#L61-L62); [core membership of each marginal vector in a convex game](https://github.com/facebookresearch/atlas-lean/blob/19bf65ce03dd92444fff0452f792f32bfa6f1145/MathlibExt/GameTheory/ConvexGame.lean#L160-L163); [convexity of the set of core allocations](https://github.com/facebookresearch/atlas-lean/blob/19bf65ce03dd92444fff0452f792f32bfa6f1145/MathlibExt/GameTheory/ImputationsAndCore.lean#L148-L150).
