# The natural homogeneous projection selects one term

Let $R$ be a commutative semiring with identity and let $M$ be an additive monoid with decidable equality; $M$ need not be commutative. Give $R[M]$ the grading in which $[m]$ has degree $m$. If $x=\sum_{m\in M}a_m[m]$ is a finite formal sum, then its degree-$i$ component, viewed back in $R[M]$, equals $a_i[i]$ for every $i\in M$. This includes $a_i=0$ when $i$ is absent from the support.

## Sources

- R. Hazrat, [*Graded Rings and Graded Grothendieck Groups*](https://arxiv.org/pdf/1405.5071v4), arXiv:1405.5071v4 (2 February 2016), Example 1.1.2, p. 12, for the components indexed by individual group elements in the integral group ring. The formula as a projection for monoids over a commutative semiring is the pinned assertion.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AddMonoidAlgebra.grade.decompose_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Grading.lean#L179 "AddMonoidAlgebra.grade.decompose_apply").
