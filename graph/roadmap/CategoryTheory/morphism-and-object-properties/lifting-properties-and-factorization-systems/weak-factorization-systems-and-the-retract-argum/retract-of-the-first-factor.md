# A lift makes an arrow a retract of its first factor

Let $i:X\to Y$, $p:Y\to Z$ and $f:X\to Z$ be morphisms in a category with $p\circ i=f$. Suppose every commutative square with $f$ on the left and $p$ on the right admits a diagonal filler. Then $f$ is a retract of $i$ in the arrow category: there are commutative squares $f\to i$ and $i\to f$ whose composite in that order is the identity square on $f$.

## Sources

- Mathlib, [`CategoryTheory.RetractArrow.ofLeftLiftingProperty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/RetractArgument.lean#L33-L38).
