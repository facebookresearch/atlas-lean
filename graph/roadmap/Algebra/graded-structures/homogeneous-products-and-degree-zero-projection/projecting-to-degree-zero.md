# Projection to the degree-zero piece as a semiring homomorphism

Let $A$ be an internally graded unital semiring, with additive pieces $A_i$ and $A_i A_j\subseteq A_{i+j}$. Assume the index monoid $I$ is additive and commutative, has decidable equality, and has a partial order satisfying

$$i\le j\quad\Longleftrightarrow\quad j=i+k\text{ for some }k\in I.$$

The degree-zero piece $A_0$ is a subsemiring, containing the unit. Sending an element $x=\sum_i x_i$ to $x_0$ defines a **unital semiring homomorphism** $A\to A_0$. In particular, the zero component of $xy$ is $x_0y_0$, in that order. Multiplication in $A$ need not commute.

## Related results

- [The irrelevant ideal of a graded semiring](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/irrelevant-ideal.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, (20.1), p. 116, for the degree-zero subring of a commutative ring graded by the nonnegative integers. The general semiring homomorphism to the degree-zero piece is the pinned construction.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [GradedRing.projZeroRingHom'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Basic.lean#L287 "GradedRing.projZeroRingHom'").
