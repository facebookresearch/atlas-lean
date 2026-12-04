# Finite equivariant triangulations give finite G-CW spaces

Let a compact Hausdorff G-space X have a finite orbit triangulation t:|K|→X/G with, for every closed n-simplex s of K, a G-homeomorphism A_n(G;H₀,…,H_n)→π⁻¹(t(s)) covering its linear simplex parameterization. Then X_+, with the disjoint fixed basepoint, has a finite based G-CW structure whose orbit-dimension n-skeleton is π⁻¹(t(K^n)) plus that basepoint.

## Proof sketch

For the chart of s, the quotient Δ_n×G→A_n factors through Δ_n×G/H_n because H_n⊂H_m for all face layers. It restricts to a G-homeomorphism on the interior Δ_n°×G/H_n and carries the boundary into lower skeleta. Compose with the supplied chart to obtain the orbit-disk characteristic map. There are finitely many compact closed chart images; their closed-cover topology gives the weak topology and the successive finite attaching pushouts. Add a disjoint fixed zero-cell. This uses the ordinary based G-CW convention allowing other zero-orbits, not LMS's connected based-cell convention.

## Depends on

- [The standard equivariant simplex of a subgroup flag](standard-equivariant-simplex.md)
- [Compact Hausdorffness of an equivariant simplex](standard-equivariant-simplex-compact-hausdorff.md)
- [compact lie g cw complex](../../normal-isotropy-homotopy-support/compact-lie-g-cw-complex.md)
- [The weak geometric realization of a simplicial complex](../source-model-interfaces/weak-simplicial-geometric-realization.md)

## Sources

- S. Illman, The Equivariant Triangulation Theorem for Actions of Compact Lie Groups, Mathematische Annalen262 (1983),487–501 — [checked source](https://gdz.sub.uni-goettingen.de/mets/PPN235181684_0262.xml), Proposition6.1 and complete characteristic-map proof p.498; Definition5.1 pp.496–497.

## Expansion

- Geometric weak simplicial realization and finite equivariant triangulation data: Represent the actual geometric weak realization of an abstract simplicial complex, or a precisely typed equivalent closed-simplex presentation; Supply the finite orbit triangulation and chart data required by I05; Keep the source proofs of compact finite support and orbit-disk characteristic maps; do not replace the geometric topology by the bare combinatorial complex or a simplicial-set carrier.
