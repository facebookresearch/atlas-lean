# The tiling sentence is satisfiable exactly when the quadrant can be tiled

Given a nonempty finite set of tile types and horizontal and vertical matching relations, consider the [tiling sentence](bounded-fragment-tiling-sentence.md) in any one of the non-recursive SCL fragments SAC, SEC and SZAE. The sentence has a model if and only if the instance admits a compatible tiling of $\mathbb N\times\mathbb N$, with no prescribed tile at the origin.

**Proof idea.** A compatible tiling gives a grid model of the sentence. Conversely, the origin is labelled, the tiling conditions propagate matching labels to horizontal and vertical successors, and the square condition makes the two length-two paths agree on a diagonal point. The source obtains a grid homomorphically in the model: its labels give a tiling of the quadrant. This does not require distinct grid coordinates to denote distinct elements of the model.

## Depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [A tiling sentence for SAC, SEC and SZAE](bounded-fragment-tiling-sentence.md)
- [Non-recursion and satisfiability in Shape Constraint Logic](non-recursive-scl-satisfiability.md)

## Proof depends on

- [The diagonal is functional at tile-labelled points in the SZAE construction](szae-diagonal-functional.md)

The extraction of a compatible tiling from a model is a remaining proof obligation.

## Expansion

The proof of Theorem 14 treats the diagonal by counting a union in SAC, by counting a named relation in SEC, and by the four auxiliary-relation conditions in SZAE. Record the passage from the grid conditions at labelled points to a quadrant tiling. The source gives the sentence in abbreviated form; its expression in the target and constraint axiom grammar also needs to be recorded.

## Sources

- P. Pareti, G. Konstantinidis and F. Mogavero, [*Satisfiability and containment of recursive SHACL*](https://doi.org/10.1016/j.websem.2022.100721), *Journal of Web Semantics* 74 (2022), 100721. [arXiv:2108.13063v2](https://arxiv.org/pdf/2108.13063v2#page=38), §7.2, proof of Theorem 14, especially the grid condition on pp. 39–41 and the two directions at the end of p. 41.
