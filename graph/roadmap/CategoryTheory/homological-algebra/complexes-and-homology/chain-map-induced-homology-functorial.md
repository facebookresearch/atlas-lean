# Homomorphisms induced on homology by chain maps are functorial

Let $C$, $D$ and $E$ be chain complexes of [abelian groups](../../../GroupTheory/group-basics/abelian-group.md): sequences of abelian groups $C_n$ with homomorphisms $\partial_n\colon C_n\to C_{n-1}$ such that $\partial_{n}\circ\partial_{n+1}=0$. A chain map $f\colon C\to D$ is a family of homomorphisms $f_n\colon C_n\to D_n$ with $\partial_n\circ f_n=f_{n-1}\circ\partial_n$; it induces $f_*\colon H_n(C)\to H_n(D)$, $f_*[a]=[f_n(a)]$, on the [homology groups](../split-and-zero-differential-complexes/classes-of-concrete-module-cycles/homology-of-chain-complex.md). For chain maps $f\colon C \to D$ and $g\colon D \to E$, $(g \circ f)_* = g_* \circ f_*$ in every degree $n$, and the identity chain map $\mathrm{id}_C$ induces $(\mathrm{id}_C)_* = \mathrm{id}_{H_n(C)}$ in every degree $n$.

## Depends on

- [Abelian group](../../../GroupTheory/group-basics/abelian-group.md)
- [Homology modules of a chain complex of $R$-modules: $H_n(C) = \ker \partial_n / \operatorname{im} \partial_{n+1}$, the $n$-cycles modulo the $n$-boundaries](../split-and-zero-differential-complexes/classes-of-concrete-module-cycles/homology-of-chain-complex.md)

## Proof depends on

None.

## Expansion

- Prove that $(g\circ f)_*=g_*\circ f_*$ and $(\mathrm{id}_C)_*=\mathrm{id}_{H_n(C)}$ for chain maps of chain complexes of abelian groups (not covered in Hatcher, 2002, §2.1, p. 111).

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002, Section 2.1, p. 111.
