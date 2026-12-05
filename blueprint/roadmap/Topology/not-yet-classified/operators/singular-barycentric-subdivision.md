# Barycentric subdivision of singular chains

Let $C$ be a preadditive category with coproducts indexed by the universe of $X$, let $R$ be a coefficient object of $C$, and let $X$ be a topological space in that universe. Write $C_*(X;R)$ for the singular chain complex. Barycentric subdivision gives the chain endomorphism $S:C_*(X;R)\to C_*(X;R)$. On the summand indexed by a singular $n$-simplex $\sigma$, its degree-$n$ component pushes the universal signed subdivision chain of $\Delta^n$ forward along $\sigma$. The universal chain is obtained by recursively subdividing the faces and coning to the barycenter. The coefficient $R$ is an object; no ring structure on it is assumed.

## Sources

- [Native construction or theorem](https://github.com/facebookresearch/atlas-lean/blob/887f3c20f9905a65622026a8987ebb04048040b4/MathlibExt/AlgebraicTopology/SingularHomology/SingularSubdivision/Operators.lean#L132), `AlgebraicTopology.genericSingSubdivHomULift`, with its surrounding signature guards.
