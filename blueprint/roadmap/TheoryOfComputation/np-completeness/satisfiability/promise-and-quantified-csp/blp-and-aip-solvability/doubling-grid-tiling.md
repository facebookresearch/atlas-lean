# Undecidability for the grid with doubling relations

The super-grid $\Gamma^+$ has universe $\{1,2,\ldots\}^3$ and a unary relation marking $(1,1,1)$. For each of the three coordinates it has two directed binary relations: one increments that coordinate by one and the other doubles it, leaving the other coordinates fixed. No algorithm decides, for finite structures $\mathbb T$ of this signature, whether $\Gamma^+\to\mathbb T$.

To reduce the quadrant problem, keep the origin predicate and the two original successor relations of a tile system. On the same tile set, interpret the third successor and all three doubling relations as full binary relations. Any tiling of the quadrant then extends constantly in the third coordinate. Conversely, restriction of a super-grid homomorphism to the plane of third coordinate one gives a quadrant tiling and retains the origin constraint.

## Depends on

- [Decidability by a machine](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of the origin-constrained quadrant problem](seeded-quadrant-tiling.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, §5, Proposition 5.2(2) and the reduction immediately following it.
