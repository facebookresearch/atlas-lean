# A monic lift with the same natural degree

Let $f:R\to S$ be a unital homomorphism of semirings, not necessarily commutative. Let $p\in S[X]$ be monic and suppose that $p$ lifts through $f$. Then there exists $q\in R[X]$ for which all three conditions hold: applying $f$ to its coefficients gives $p$, the natural degree of $q$ equals that of $p$, and $q$ is monic.

Here the natural degree is the largest exponent with nonzero coefficient for a nonzero polynomial, and is $0$ for the zero polynomial. Monic means that the coefficient at the natural degree is the multiplicative identity. This convention includes a target with $0=1$; the conclusion uses natural degree, not degree with a separate value for zero.

## Sources

- The Stacks Project, *Algebra*, [proof of the lemma on the dimension of affine space](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L27668-L27682), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, for a monic polynomial lifted with its degree preserved through a quotient onto a field. The pinned natural-degree formulation also covers a zero target semiring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.lifts_and_natDegree_eq_and_monic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Lifts.lean#L188 "Polynomial.lifts_and_natDegree_eq_and_monic").
