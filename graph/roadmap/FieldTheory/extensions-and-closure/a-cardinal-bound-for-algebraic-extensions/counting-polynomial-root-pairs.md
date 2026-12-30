# Counting elements by pairs of polynomials and roots

Let $R$ and $L$ be commutative integral domains with a unital $R$-algebra structure on $L$. Assume $L$ is torsion-free as an $R$-module: multiplication by a nonzero scalar is injective. Assume also that every $x\in L$ is algebraic over $R$, meaning some nonzero polynomial in $R[X]$ vanishes at $x$ after its coefficients are mapped to $L$.

For each $p\in R[X]$, let $Z_L(p)$ be the set of distinct roots in $L$ of its coefficient image, with the convention that the zero polynomial contributes the empty set. There is a cardinal inequality

$$|L|\ \leq\ \left|\{(p,x):p\in R[X],\ x\in Z_L(p)\}\right|.$$

The polynomial is part of the pair: the same element may be paired with different polynomials. A repeated root of one polynomial gives only one pair with that polynomial. The cardinalities are compared in a common universe; the rings need not be given in the same universe.

## Sources

- The Stacks Project, [Lemma 9.8.9 (Tag 09GK)](https://stacks.math.columbia.edu/tag/09GK), statement revision `611da6686f6e84cb98fe2176cba2d33e8c702d0f`, proof at revision `c043efe472ce18f9d0a3cc215bba228ddef724be`, for covering an algebraic extension **of fields** by finite root sets of nonconstant polynomials. The pair bound for torsion-free algebras of domains is the pinned result.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.IsAlgebraic.lift_cardinalMk_le_sigma_polynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/Cardinality.lean#L32 "Algebra.IsAlgebraic.lift_cardinalMk_le_sigma_polynomial").
