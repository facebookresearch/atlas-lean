# A tile system with no computable quadrant tiling

There is a finite tile system $\mathbb T$ for the quadrant $\Gamma$ with an origin constraint such that $\Gamma\to\mathbb T$, but no homomorphism $\Gamma\to\mathbb T$ is computable. Thus a valid tiling exists, yet for every valid tiling there is no machine that returns its tile at every input position $(i,j)$, with the two positive coordinates written in decimal. This concerns a single tile system, not a procedure faced with an unknown system.

## Expansion

Encode the successive configurations of a machine in tile rows so that the initial row may carry an infinite input. Use Hanf’s machine with a nonempty set of nonhalting inputs but no computable one, and show that a computable tiling would recover such an input from its initial row.

## Depends on

- [The quadrant grid and its origin constraint](seeded-quadrant-tiling.md)

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070; arXiv:2504.04639v4, Proposition 4.2(3), §5 (encoding) and Appendix A.2 (quadrant version).
- William Hanf, “Nonrecursive Tilings of the Plane. I,” *Journal of Symbolic Logic* 39 (1974), 283–285 (the plane version).
