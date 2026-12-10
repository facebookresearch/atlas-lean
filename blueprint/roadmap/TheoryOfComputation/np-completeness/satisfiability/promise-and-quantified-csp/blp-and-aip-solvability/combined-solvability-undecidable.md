# BLP+AIP solvability is undecidable on left domains of size at most five

There is no algorithm that, given a finite promise template $(\mathbb A,\mathbb B)$ with $|A|\le5$, decides whether BLP+AIP solves $\mathrm{PCSP}(\mathbb A,\mathbb B)$. In other words, $\mathcal S^{\mathrm{BLP+AIP}}_5$ is undecidable. It is the relaxation requiring a *compatible* rational and integer solution whose power is at issue. The bound five applies only to $A$ and is not asserted to be minimal.

## Expansion

Use the interpretation in §9.3.1 whose global structure is finitely equivalent to the three-dimensional super-grid. Prove internality at arity six and bound the arities of the universe and description predicates by five. Transfer the super-grid homomorphism problem to the minion of compatible pairs via the finite-template construction; finite equivalence suffices here because the tiling targets are finite.

## Depends on

- [Relaxation solvability and the families of templates](relaxation-solvability.md)
- [Decidability by a machine](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The minion characterization of relaxation solvability](minion-characterization.md)
- [Undecidability for the grid with doubling relations](doubling-grid-tiling.md)
- [Representing bounded-arity minors by a promise template](bounded-arity-template.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, Theorem 3.3(2), Proposition 5.2(2) and §9.3.1.
