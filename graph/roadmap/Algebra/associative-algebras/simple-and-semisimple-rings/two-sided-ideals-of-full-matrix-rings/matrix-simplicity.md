# Full matrix rings over simple rings are simple

Let $R$ be a simple associative ring with identity, and let $S$ be a nonempty finite set. The ring $M_S(R)$ of square matrices over $R$ is simple: it is nonzero and its only two-sided ideals are zero and the whole ring. This implication does not require $R$ to be a division ring or an Artinian ring.

## Related results

- [Simplicity of a ring and its two-sided ideals](../simple-ring.md)
- [A simple Artinian ring is a full matrix ring](../simple-artinian.md)

## Sources

- [*Matrix ring*](https://encyclopediaofmath.org/index.php?title=Matrix_ring&oldid=39111), *Encyclopedia of Mathematics*, oldid 39111, two-sided ideals paragraph.
- Rutgers, [*Mathematics 552, Algebra II*](https://sites.math.rutgers.edu/~tunnell/courses/552/552-sp21/AWnew.pdf), Spring 2021, §1.4, p. 3, for the matrix-unit argument over a division ring. The coefficient ring need not be a division ring in the theorem here.
- The statement on this page is proved here in Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsSimpleRing.matrix](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleRing/Matrix.lean#L23 "IsSimpleRing.matrix").
