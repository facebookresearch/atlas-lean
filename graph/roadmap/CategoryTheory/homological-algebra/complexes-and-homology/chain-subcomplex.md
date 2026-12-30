# Subcomplex of a chain complex of modules

Let $R$ be a ring with identity and $C$ a chain complex of left $R$-modules with boundary maps $\partial_n\colon C_n\to C_{n-1}$ for $n\in\mathbb Z$. A *subcomplex* $A$ of $C$ consists of submodules $A_n\subseteq C_n$ such that $\partial_n(A_n)\subseteq A_{n-1}$ for every $n$.

The boundary of $A$ in degree $n$ is the restriction $A_n\to A_{n-1}$ sending $a$ to $\partial_n(a)$. With these boundaries the modules $A_n$ form a chain complex.

## Depends on

- [Ring with identity](../../../Algebra/rings-and-fields/ring-with-identity.md)
- [Module](../../../Algebra/modules/module.md)
- [Linear map](../../../Algebra/modules/linear-map.md)
- [Chain complexes](chain-complex.md)
- [Submodule](../../../Algebra/modules/submodule.md)

## Proof depends on

None.

## Sources

- Donu Arapura, [*Homological Algebra*](https://www.math.purdue.edu/~arapura/algebra/homological.pdf), Purdue University lecture notes, 1 April 2020, §1.1, pp. 3–4, §2.8, pp. 15–16, and §§8.1 and 8.4, pp. 58–60 (the subcomplex immediately before Example 8.7). In the notes' cochain indexing $C^j=C_{-j}$, use the one-step filtration $F^0 C^j=C^j$, $F^1 C^j=A_{-j}$ and $F^p C^j=0$ for $p\ge 2$. The condition on the boundary is preservation of $F^1$.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [LinearMap.restrict and LinearMap.coe_restrict_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Submodule/LinearMap.lean#L207-L215), for the restricted maps.
