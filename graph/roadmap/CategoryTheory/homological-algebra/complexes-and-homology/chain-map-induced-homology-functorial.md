# Homomorphisms induced on homology by chain maps are functorial

Let $f\colon C \to D$ and $g\colon D \to E$ be chain maps between chain complexes of [abelian groups](../../../GroupTheory/group-basics/abelian-group.md). Then $(g \circ f)_* = g_* \circ f_*$ as homomorphisms $H_n(C) \to H_n(E)$ of [homology groups](../classes-of-concrete-module-cycles/homology-of-chain-complex.md) in every degree $n$, and the identity chain map $\mathrm{id}_C\colon C \to C$ induces the identity homomorphism $(\mathrm{id}_C)_* = \mathrm{id}_{H_n(C)}$ in every degree $n$.

## Depends on

- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Homology modules of a chain complex of $R$-modules: $H_n(C) = \ker \partial_n / \operatorname{im} \partial_{n+1}$, the $n$-cycles modulo the $n$-boundaries](../classes-of-concrete-module-cycles/homology-of-chain-complex.md)

## Proof depends on

None.

## Expansion

- Define chain complexes of abelian groups (Hatcher, §2.1, p. 106).
- Define chain maps between chain complexes (Hatcher, §2.1, p. 111).
- Define the homomorphism $f_*\colon H_n(C) \to H_n(D)$ induced by a chain map $f$ (Hatcher, §2.1, Proposition 2.9, p. 111).

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002, Section 2.1, p. 111 (properties (i)–(ii) after Proposition 2.9).
