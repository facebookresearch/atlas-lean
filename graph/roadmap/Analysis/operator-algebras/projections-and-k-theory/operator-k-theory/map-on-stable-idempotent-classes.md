# The map on stable idempotent classes

Let $A$ and $B$ be complex C-star algebras, possibly nonunital, and let
$\varphi:A\to B$ be a complex-linear star homomorphism, not required to
preserve a unit. On a finite matrix $e=(e_{ij})$ write
$\varphi_n(e)=(\varphi(e_{ij}))$ for entrywise application in size $n$.

The functor $V$ assigns to $\varphi$ the additive monoid homomorphism

$$
V(\varphi):V(A)\longrightarrow V(B),\qquad
[e]\longmapsto [\varphi_n(e)] \quad(e^2=e\in M_n(A)).
$$

The class on the right is independent of the corner and of the choice of
algebraically equivalent idempotent. These maps satisfy
$V(\mathrm{id}_A)=\mathrm{id}_{V(A)}$ and
$V(\psi\circ\varphi)=V(\psi)\circ V(\varphi)$ for every further such
homomorphism $\psi:B\to C$ into a possibly nonunital complex C-star algebra.

## Depends on

- [Stable idempotent classes](stable-idempotent-classes.md).
- [Block addition of stable idempotent classes](block-addition-of-stable-idempotent-classes.md).
- [Finite-corner inclusions](../../../../LinearAlgebra/matrix-algebra/infinite-and-stable-matrix-algebras/stable-matrix-algebra-and-finite-stage-products/of-finite.md).

## Proof depends on

- [Entries after zero padding](../../matrices-over-c-star-algebras/padding/zero-extend-star-alg-hom-apply-entry.md).
- [Entrywise maps preserve matrix products](../functoriality-of-finite-matrix-projection-classe/c-star-matrix-map-mul.md).
- [Entrywise maps preserve block diagonals](../functoriality-of-finite-matrix-projection-classe/block-diagonal-map.md).

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press, 1998, §5.2 ([source inventory](../../../../../sources/functional-analysis-operator-k-foundations.md#relative-k0-scope)).
