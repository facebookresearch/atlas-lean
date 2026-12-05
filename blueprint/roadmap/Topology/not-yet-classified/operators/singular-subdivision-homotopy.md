# The subdivision homotopy of singular chains

Let $C$ be a preadditive category with coproducts indexed by the universe of $X$, let $R$ be a coefficient object of $C$, and let $X$ be a topological space in that universe. Write $C_*(X;R)$ for the singular chain complex. There is a chain homotopy from the identity to barycentric subdivision $S$. Its degree-one components $T_n:C_n(X;R)\to C_{n+1}(X;R)$ push the universal affine homotopy chains forward along each singular simplex and satisfy $\partial T+T\partial=\mathrm{id}-S$, with $\partial T_0=\mathrm{id}-S_0$ in degree zero.

## Sources

- [Native construction or theorem](https://github.com/facebookresearch/atlas-lean/blob/887f3c20f9905a65622026a8987ebb04048040b4/MathlibExt/AlgebraicTopology/SingularHomology/SingularSubdivision/Operators.lean#L572), `AlgebraicTopology.genericSingSubdivHomotopyULift`, with its surrounding signature guards.
