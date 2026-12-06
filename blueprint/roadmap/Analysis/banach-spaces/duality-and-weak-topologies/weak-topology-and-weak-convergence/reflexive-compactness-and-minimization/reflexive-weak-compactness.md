# Reflexivity and weak compactness of the unit ball

Let $E$ be a real Banach space, $E^*$ its continuous dual and $E^{**}=(E^*)^*$.
Write $J:E\to E^{**}$ for $J(x)(f)=f(x)$. The space is reflexive when $J$ is onto.
It is reflexive if and only if its closed unit ball is compact for
$\sigma(E,E^*)$, the coarsest topology making all $f\in E^*$ continuous.

## Proof sketch

Hahn–Banach makes $J$ isometric. If $J$ is onto, weak and bidual weak-star
evaluations correspond and Alaoglu compactness transports to the unit ball of $E$.
Conversely the canonical image of a weakly compact unit ball is weak-star compact
and closed; Goldstine density identifies it with the bidual unit ball. Scaling
gives surjectivity of $J$.

## Depends on

- [Normed vector spaces](../../../normed-spaces/normed-space.md)
- [Complete spaces](../../../../../Topology/uniform-spaces/complete-space.md)
- [Continuous duals](../../../../../Topology/topological-modules/dual-space.md)
- [Weak-star topology on a continuous dual](../../../../../Topology/topological-modules/weak-star-topology.md)
- [Compact spaces](../../../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [Banach–Alaoglu–Bourbaki theorem](../../banach-alaoglu-theorem/banach-alaoglu-bourbaki.md)
- [Goldstine's theorem](../../goldstine.md)
- [Norm-preserving Hahn–Banach extension](../../hahn-banach-theorem/hahn-banach-norm-preserving-extension.md)

## Sources

- Haim Brézis, Functional Analysis, Sobolev Spaces and Partial Differential Equations, Universitext, Springer, 2011, DOI 10.1007/978-0-387-70914-7 — [checked edition](https://www.math.utoronto.ca/almut/Brezis.pdf), Theorem 3.17 and proof, printed pp. 67–69.
