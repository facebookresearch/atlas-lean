# Homology modules of a chain complex of $R$-modules: $H_n(C) = \ker \partial_n / \operatorname{im} \partial_{n+1}$, the $n$-cycles modulo the $n$-boundaries

Let $R$ be a ring and let $C = (C_n, \partial_n)_{n \in \mathbb{Z}}$ be a chain complex of $R$-modules. Thus each $C_n$ is an $R$-module, each $\partial_n\colon C_n \to C_{n-1}$ is an $R$-module homomorphism, and $\partial_n \circ \partial_{n+1} = 0$ for all $n$. The *$n$-cycles* of $C$ form the submodule $Z_n(C) = \ker \partial_n$ of $C_n$. The *$n$-boundaries* form the submodule $B_n(C) = \operatorname{im} \partial_{n+1}$ of $C_n$. Since $\partial_n \partial_{n+1} = 0$, we have $B_n(C) \subseteq Z_n(C)$. The *$n$-th homology module* of $C$ is the quotient $R$-module

$$H_n(C) = Z_n(C)/B_n(C) = \ker \partial_n / \operatorname{im} \partial_{n+1}.$$

The class of a cycle $z$ in $H_n(C)$ is written $[z]$. Chain complexes of abelian groups are the case $R = \mathbb{Z}$, and there $H_n(C)$ is called the $n$-th *homology group* of $C$.

## Depends on

- [Ring, not necessarily with an identity element](../../../../Algebra/rings-and-fields/ring.md)
- [Chain complexes](../../complexes-and-homology/chain-complex.md)
- [Submodule](../../../../Algebra/modules/submodule.md)
- [Kernel of a linear map as a submodule of its source](../../../../Algebra/modules/kernel-linear-map.md)
- [Range of a linear map](../../../../Algebra/modules/range-linear-map.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:
  `LinearMap.range_le_ker_iff` for the inclusion of boundaries in cycles.
  For modules over a ring with identity, see `HomologicalComplex.homology`
  for the reduction to two consecutive differentials and
  `CategoryTheory.ShortComplex.moduleCatToCycles`,
  `CategoryTheory.ShortComplex.moduleCatLeftHomologyData` and
  `CategoryTheory.ShortComplex.moduleCatHomologyIso` for the quotient description.
- Original reference for mathgraph record `mg_58a859460365c325e8bb1288`:
  Peter J. Hilton and Urs Stammbach, *A Course in Homological Algebra*, 2nd edition,
  Graduate Texts in Mathematics, vol. 4, Springer-Verlag, 1997 (not read; unverified).
