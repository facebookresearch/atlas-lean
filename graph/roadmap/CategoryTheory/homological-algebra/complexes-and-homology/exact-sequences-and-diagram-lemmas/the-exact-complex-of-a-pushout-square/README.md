# The exact complex of a pushout square

Let $t:A\to B$, $l:A\to C$, $r:B\to D$, $b:C\to D$ form a pushout square in an abelian category. The complex with maps $(t,-l):A\to B\oplus C$ and $[r,b]:B\oplus C\to D$ is exact at $B\oplus C$, the biproduct of $B$ and $C$. Here $(t,-l)$ is specified by its two projections and $[r,b]$ by its restrictions to the two summands.

## Idea

The minus sign turns commutativity of the square into a zero composite. Passing to the biproduct then expresses the pushout relation by a single cokernel.

## Statements

- [The exact complex of a pushout square — statement](statement.md) (`CategoryTheory.IsPushout.exact_shortComplex`)

## In Mathlib

- [Construct the two arrows from an unbundled commutative square (`CategoryTheory.CommSq.shortComplex`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/CommSq.lean#L52 "CategoryTheory.CommSq.shortComplex")
- [Characterize the pushout by its cokernel cofork (`CategoryTheory.Square.isPushoutEquivIsColimitCokernelCofork`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Square.lean#L36 "CategoryTheory.Square.isPushoutEquivIsColimitCokernelCofork")
