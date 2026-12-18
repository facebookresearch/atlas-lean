# Smooth additive Cousin data split on every open set

Let $(h_{ij})$ be smooth additive Cousin data on an open cover of $U\subseteq\mathbb C^n$. There exist smooth complex-valued functions $a_i$ on $U_i$ with $a_i-a_j=h_{ij}$. Neither the cover nor its index set is required to be finite.

## Depends on

- [Additive Cousin data and their solutions](additive-difference-data.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Existence of smooth partitions of unity](../../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md): take a smooth locally finite partition $(\rho_j)$ subordinate to the cover of $U$. On $U_i$ sum $a_i=\sum_j\rho_j h_{ij}$, with each term zero off the support of $\rho_j$. Subordination by closed supports makes this extension smooth. On $U_i\cap U_k$, $h_{ij}-h_{kj}=h_{ik}$ wherever $\rho_j$ contributes; summing gives the required difference.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §4.6, Lemma 4.6.4 and its proof, p. 153.
