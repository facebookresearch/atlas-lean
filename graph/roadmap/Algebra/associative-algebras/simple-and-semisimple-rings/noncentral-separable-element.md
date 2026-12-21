# A separable element outside the center of a division ring

Let $D$ be a noncommutative division ring and let $K=Z(D)$ be its center. Suppose that $D$ is algebraic over $K$: every element of $D$ satisfies a nonzero polynomial with coefficients in $K$.

The Jacobson–Noether theorem asserts that there exists $x\in D\setminus K$ whose minimal polynomial over $K$ has no repeated root in a splitting field. Thus the separable element can be chosen outside the center; the hypothesis does not require $D$ to be finite-dimensional over $K$.

## Related results

- [Coprimality test for polynomial separability](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/separability-and-the-formal-derivative.md)
- [A simple Artinian ring is a full matrix ring](simple-artinian.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [JacobsonNoether.exists_separable_and_not_isCentral](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/JacobsonNoether.lean#L112 "JacobsonNoether.exists_separable_and_not_isCentral").
