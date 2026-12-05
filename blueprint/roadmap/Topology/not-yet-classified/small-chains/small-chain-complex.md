# The small singular chain complex of a family

Let $C$ be a preadditive category with coproducts indexed by the universe of $X$, let $R$ be a coefficient object of $C$, and let $X$ be a topological space in that universe. Write $C_*(X;R)$ for the singular chain complex. For any family $\mathcal U=(U_i)$ of subsets of $X$, form the singular simplicial subcomplex consisting of simplices whose images lie in some $U_i$. Its chain complex with coefficient $R$ is $C_*^{\mathcal U}(X;R)$. No covering or openness hypothesis is required for this construction.

## Source formulation

### Small Chain Complex

Small chains are ordinary simplicial chains of the subordinate subcomplex.

## Sources

- [Native construction or theorem](https://github.com/facebookresearch/atlas-lean/blob/887f3c20f9905a65622026a8987ebb04048040b4/MathlibExt/AlgebraicTopology/SingularHomology/SmallChains.lean#L206), `AlgebraicTopology.smallChainComplex`, with its surrounding signature guards.
