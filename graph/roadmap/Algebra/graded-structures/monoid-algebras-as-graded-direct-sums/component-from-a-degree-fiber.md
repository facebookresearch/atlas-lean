# The component supported on one degree fiber

Let $R$ be a commutative semiring with identity. For a set $M$, write $R[M]$ additively for the finitely supported coefficient functions $M\to R$, written as finite sums $\sum_m a_m[m]$. For a function $f:M\to D$ into a set of degree labels and an element $i\in D$, define the degree-$i$ submodule by

$$A_i=\left\{\sum_m a_m[m]: a_m\ne0\ \Longrightarrow\ f(m)=i\ \text{for every }m\in M\right\}.$$

This specifies a submodule even when $M$ and $D$ have no monoid operations. It makes no multiplicative grading claim for an arbitrary labeling. An empty fiber gives the zero submodule, not the empty set.

## Sources

- R. Hazrat, [*Graded Rings and Graded Grothendieck Groups*](https://arxiv.org/pdf/1405.5071v4), arXiv:1405.5071v4 (2 February 2016), §1.1.2, first display on p. 15, for gathering the components of a group-graded ring over the fibers of a group homomorphism, with zero component for an empty fiber. The pinned submodule definition requires only a labeling of a set.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AddMonoidAlgebra.gradeBy](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Grading.lean#L49 "AddMonoidAlgebra.gradeBy").
