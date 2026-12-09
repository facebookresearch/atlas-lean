# BLP solvability is undecidable on left domains of size at most two

There is no algorithm that, given a finite promise template $(\mathbb A,\mathbb B)$ with $|A|\le2$, decides whether BLP solves $\mathrm{PCSP}(\mathbb A,\mathbb B)$. That is, $\mathcal S^{\mathrm{BLP}}_2$ is undecidable. This does not concern the feasibility of an individual rational linear program, nor does it require the right domain to be Boolean.

## Expansion

Construct the quadrant interpretation in the rational probability minion (§9.2.2). Encode positions by binary probability vectors and verify that the internal references recover the two successor relations. Combine this interpretation and its binary description predicates with the finite-template construction of §8, then apply the solvability characterization.

## Depends on

- [Relaxation solvability and the families of templates](relaxation-solvability.md)
- [Decidability by a machine](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The minion characterization of relaxation solvability](minion-characterization.md)
- [Undecidability of origin-constrained quadrant tiling](seeded-quadrant-tiling.md)
- [Representing bounded-arity minors by a promise template](bounded-arity-template.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, Theorem 3.2(3), Theorem 8.1 and §9.2.2.
