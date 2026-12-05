# Subdivision preserves a small simplex support

Let $C$ be a preadditive category with coproducts indexed by the universe of $X$, let $R$ be a coefficient object of $C$, and let $X$ be a topological space in that universe. Write $C_*(X;R)$ for the singular chain complex. Let $\mathcal U$ be any family of subsets of $X$, let $n,k\geq0$, and let $\sigma$ be a singular $n$-simplex subordinate to that family. The morphism $R\to C_n(X;R)$ obtained from its summand inclusion followed by $S^k$ factors through $C_n^{\mathcal U}(X;R)\to C_n(X;R)$. No covering or openness hypothesis is required.

## Source formulation

### Small Chain iterate factors ULift

Subdivision of a subordinate singular simplex factors through the
small-chain inclusion in an arbitrary universe.

## Sources

- [Native construction or theorem](https://github.com/facebookresearch/atlas-lean/blob/887f3c20f9905a65622026a8987ebb04048040b4/MathlibExt/AlgebraicTopology/SingularHomology/SingularSubdivision/QuasiIso.lean#L531), `AlgebraicTopology.smallChain_iterate_factorsULift`, with its surrounding signature guards.
