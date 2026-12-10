# AIP solvability is undecidable on left domains of size at most two

There is no algorithm that, given a finite promise template $(\mathbb A,\mathbb B)$ with $|A|\le2$, decides whether AIP solves $\mathrm{PCSP}(\mathbb A,\mathbb B)$. Equivalently, the family $\mathcal S^{\mathrm{AIP}}_2$ is undecidable. The input here is the template, not an instance of the affine integer system. No two-element bound is imposed on $B$.

## Expansion

A good expansion adds pages for the source's quadrant interpretation in the affine integer minion (§9.1.2) and for its combination with the finite-template construction of §8 (Theorem 8.1), each citing its locator.

## Depends on

- [Relaxation solvability and the families of templates](relaxation-solvability.md)
- [Decidability by a machine](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The minion characterization of relaxation solvability](minion-characterization.md)
- [Undecidability of origin-constrained quadrant tiling](seeded-quadrant-tiling.md)
- [Representing bounded-arity minors by a promise template](bounded-arity-template.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, Theorem 3.1(3), Theorem 8.1 and §9.1.2.
