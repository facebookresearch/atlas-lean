# Quotient of a chain complex by a subcomplex

Let $R$ be a ring with identity and $C$ a chain complex of left $R$-modules with boundaries $\partial_n\colon C_n\to C_{n-1}$ for $n\in\mathbb Z$. Let $A$ be a subcomplex: each $A_n$ is a submodule of $C_n$ and $\partial_n(A_n)\subseteq A_{n-1}$.

The *quotient chain complex* $C/A$ has $(C/A)_n=C_n/A_n$. Its boundary in degree $n$ is the unique $R$-linear map

$$
\bar\partial_n\colon C_n/A_n\longrightarrow C_{n-1}/A_{n-1},\qquad
c+A_n\longmapsto \partial_n(c)+A_{n-1}.
$$

The subcomplex condition makes this independent of the representative $c$. Since $\partial_{n-1}\circ\partial_n=0$, the induced maps satisfy $\bar\partial_{n-1}\circ\bar\partial_n=0$. For $R=\mathbb Z$ this is the quotient construction for chain complexes of abelian groups.

## Depends on

- [Ring with identity](../rings-and-fields/ring-with-identity.md)
- [Module](module.md)
- [Linear map](linear-map.md)
- [Submodule](submodule.md)
- [Chain complexes](../../CategoryTheory/homological-algebra/complexes-and-homology/chain-complex.md)
- [Subcomplex of a chain complex of modules](../../CategoryTheory/homological-algebra/complexes-and-homology/chain-subcomplex.md)
- [Quotient module](quotient-module.md)
- [Universal property of the quotient module: factorization](quotient-module-lift.md). The map $c\mapsto\partial_n(c)+A_{n-1}$ vanishes on $A_n$.
- [Universal property of the quotient module: uniqueness](quotient-module-map-uniqueness.md)
- [Induced map between quotient modules](induced-map-quotient-modules.md)
- [Integer modules and abelian groups](../not-yet-classified/int-equivalence.md)

## Proof depends on

- [Composition of induced maps between quotient modules](quotient-module-map-composition.md)
- [The zero map induces zero on quotient modules](quotient-module-map-zero.md)

## Sources

- Donu Arapura, [*Homological Algebra*](https://www.math.purdue.edu/~arapura/algebra/homological.pdf), Purdue University lecture notes, 1 April 2020, §1.1, pp. 3–4, §2.8, pp. 15–16, and §§8.1 and 8.4, pp. 58–60 (one-step filtrations and the quotient complex immediately before Example 8.7). With $C^j=C_{-j}$, $F^0 C^j=C^j$, $F^1 C^j=A_{-j}$ and $F^p C^j=0$ for $p\ge 2$, the quotient here is the graded piece at filtration index $0$.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Submodule.mapQ and its formula on classes, zero maps and composites](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Basic.lean#L165-L195) and [Submodule.quot_hom_ext](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Quotient/Defs.lean#L219-L223) for uniqueness.
- Peter J. Hilton and Urs Stammbach, *A Course in Homological Algebra*, 2nd edition, Graduate Texts in Mathematics, vol. 4, Springer-Verlag, 1997 (not read; unverified).
