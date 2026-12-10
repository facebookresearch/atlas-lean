# Undecidability of tiling the quadrant with an origin constraint

Let $\Gamma$ have universe $\{1,2,\ldots\}^2$, a unary relation $O=\{(1,1)\}$, and two directed binary relations for a unit step east and a unit step north. For finite structures $\mathbb T$ of this signature, membership in $\operatorname{Hom}(\Gamma,\cdot)=\{\mathbb T:\Gamma\to\mathbb T\}$ is undecidable.

Here $T$ is a set of tile types: $O^{\mathbb T}$ specifies which tiles may appear at the origin, and the two binary relations of $\mathbb T$ specify allowed neighbors. In particular, allowing *every* tile at the origin recovers the unseeded quadrant problem. Thus a decider for this formulation would also decide that problem.

## Depends on

- [The quadrant tiling problem](../../../../undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Decidability by a machine](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quadrant tiling is undecidable even without an origin constraint](../../../../undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, §4, Proposition 4.2(2); Appendix A.1 gives the machine-to-tiling reduction.
