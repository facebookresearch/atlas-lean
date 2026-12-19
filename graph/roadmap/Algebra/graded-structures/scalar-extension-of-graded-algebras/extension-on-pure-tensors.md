# The extended map on a pure tensor

Let $R\to S$ be a map of commutative semirings with identity and $I$ an additive monoid with decidable equality. Let $A=\bigoplus_{i\in I}A_i$ be a graded $R$-algebra and $B=\bigoplus_{i\in I}B_i$ a graded $S$-algebra; both are unital and may be noncommutative. Use on $B$ the $R$-algebra structure compatible with $R\to S\to B$. On extending scalars in $A$, degree $i$ is the $S$-span of $1\otimes A_i$; on restricting scalars in $B$, the subsets $B_i$ do not change.

Let $f:A\to B$ be a degree-preserving $R$-algebra map and let $\widetilde f:S\otimes_R A\to B$ be the graded $S$-algebra map corresponding to it by [the universal property](universal-property.md). For every $s\in S$ and $a\in A$ one has

$$\widetilde f(s\otimes a)=s\cdot f(a),$$

where the dot denotes the scalar action of $S$ on $B$. The input $a$ need not itself be homogeneous.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (8.22), p. 53, for the induced map on simple tensors given the two factor maps into an ordinary commutative algebra. The displayed formula here is for the graded scalar-extension correspondence.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [GradedAlgHom.liftEquiv_tmul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/TensorProduct.lean#L136 "GradedAlgHom.liftEquiv_tmul").
