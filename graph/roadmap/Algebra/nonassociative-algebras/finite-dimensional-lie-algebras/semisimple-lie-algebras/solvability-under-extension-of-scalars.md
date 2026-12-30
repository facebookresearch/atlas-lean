# Solvability under extension of scalars

Let $k$ be a [field](../../../rings-and-fields/field.md), $k'$ a field containing $k$, and $\mathfrak g$ a [Lie algebra](../solvable-and-nilpotent-lie-algebras/lie-algebra.md) over $k$. Its extension of scalars is the Lie algebra $\mathfrak g_{k'}=k'\otimes_k\mathfrak g$ over $k'$, whose bracket is the $k'$-bilinear extension of

$$
[a\otimes x,b\otimes y]=ab\otimes[x,y]
$$

for $a,b\in k'$ and $x,y\in\mathfrak g$. Then $\mathfrak g$ is [solvable](../solvable-and-nilpotent-lie-algebras/solvable-lie-algebra.md) if and only if $\mathfrak g_{k'}$ is solvable.

More generally, let $R$ be a commutative ring, $A$ a commutative $R$-algebra that is [faithfully flat](../../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/faithfully-flat-module.md) as an $R$-module, and $L$ a Lie algebra over $R$. Then $A\otimes_R L$ is solvable if and only if $L$ is solvable.

## Sources

- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`LieAlgebra.isSolvable_tensorProduct_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Solvable.lean#L297-L309) and [`LieAlgebra.ExtendScalars.bracket_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/BaseChange.lean#L60-L61); for the field case, [freeness of vector spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Basis/VectorSpace.lean#L154-L156) and [faithful flatness of nonzero free modules](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/FaithfullyFlat/Basic.lean#L209-L210).
- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (May 5, 2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §3, Proposition 3.3 and its proof, p. 34.
- Version read: J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (5 May 2013), PDF SHA-256 05c64b4c07d419fb67094d446167be4ec98f1e1bdccd9f066c7903d991d2815a.
