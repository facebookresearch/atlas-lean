# The undecidability question for common multiple shapes

Given two finite sets $S_1,S_2$ of simple polyominoes, is there a polyomino $X$ of positive area that can be tiled separately by copies of pieces of $S_1$ and by copies of pieces of $S_2$? Each type may be used repeatedly. The target is not specified and may have holes, even though the pieces do not. If $\widehat S$ is the set of polyominoes tileable by copies from $S$, the question is whether $\widehat S_1\cap\widehat S_2$ is nonempty.

Banbara, Minato, Ono and Uehara state in Theorem 5 that this decision problem is undecidable even for small polyominoes. In their terminology a set $S$ is small if its largest piece has $O(|S|^c)$ cells for a positive constant $c$. Their proof outline uses separate palettes with only the boundary color in common: one set of jigsaw pieces forces the outline of a rectangle and the other is intended to encode a Post correspondence instance inside it.

## Depends on

- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Eleven jigsaw pieces force a rectangle](eleven-piece-rectangle-frame.md)
- [From a Post correspondence solution to a jigsaw rectangle](post-solution-to-jigsaw-rectangle.md)
- [Binary edge profiles for jigsaw pieces](binary-edge-profiles.md)
- [The Post correspondence problem is undecidable](../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)

## Expansion

The missing step is a source-verified converse: a common tiling must yield a **nonempty** Post correspondence solution with both the same indices and the same letters. In particular, the first letters must be checked when the starts of two word strips lie in the same column and their index path goes straight down. The forward construction alone does not establish undecidability. The [bordered finite-rectangle domino problem](../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-problem-is-undecidable.md) has a related formulation, with separate border conditions; it is not the reduction given in Lemma 4.

## Remarks

The one-piece-per-set case is known as polyform compatibility. The shape logic puzzle is different: it uses each supplied piece once. Section 3 gives a polynomial-time algorithm for that puzzle when the number of pieces is constant and proves strong NP-completeness for small rectangles when the number can vary.

## Sources

- M. Banbara, S. Minato, H. Ono and R. Uehara, “On the Computational Complexity of Generalized Common Shape Puzzles”, [SOFSEM 2024](https://doi.org/10.1007/978-3-031-52113-3_4), pp. 55–68. [arXiv:2305.10749v1](https://arxiv.org/abs/2305.10749v1), §2, p. 4 (input, copies, holes, smallness); §3, Observation 1 and Theorem 2, pp. 4–5 (shape logic); §4.1, proof of Lemma 4, pp. 7–8 and 10 (word strips, straight connector and converse); Theorem 5 and its proof outline, pp. 10–11 (the undecidability statement and its proposed reduction).
