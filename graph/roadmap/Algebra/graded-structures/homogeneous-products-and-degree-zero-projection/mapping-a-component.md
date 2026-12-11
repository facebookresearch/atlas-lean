# Degree-preserving maps commute with extracting components

Let $A$ and $B$ be unital semirings internally graded by additive submonoids over the same additive monoid $I$ with decidable equality. Let $f:A\to B$ be a unital semiring homomorphism taking the degree-$i$ piece of $A$ into the degree-$i$ piece of $B$ for every $i$. For any $x\in A$ and $i\in I$,

$$f(x_i)=\bigl(f(x)\bigr)_i.$$

Here $x_i$ is the component in the source and the component on the right is taken in the target. The equality is in $B$; injectivity and surjectivity of $f$ are not assumed.

## Related results

- [Degree-preserving algebra homomorphisms](https://github.com/facebookresearch/atlas-lean/blob/4bc69d08520b10f2a642a5415dcd3a2fb2ce3476/graph/roadmap/Algebra/graded-structures/scalar-extension-of-graded-algebras/degree-preserving-algebra-homomorphisms.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [GradedRingHom.map_directSumDecompose](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/RingHom.lean#L301 "GradedRingHom.map_directSumDecompose").
