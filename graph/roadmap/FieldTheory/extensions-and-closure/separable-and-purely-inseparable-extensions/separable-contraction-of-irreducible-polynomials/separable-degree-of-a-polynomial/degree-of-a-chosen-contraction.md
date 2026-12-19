# Defining the separable degree using a chosen contraction

Let $R$ be a commutative semiring and $q$ a natural number. Suppose $f\in R[X]$ can be written $f(X)=g(X^{q^m})$ for some separable $g\in R[X]$ and some $m\in\mathbb N$. Choose such a contraction $g$ using this existence hypothesis. The **separable degree** attached to the hypothesis is the natural degree of that chosen polynomial:

$$d=\operatorname{natdeg}(g).$$

Here natural degree takes the value zero on the zero polynomial. This is a definition using a choice; it does not assert that every possible choice has the same degree. The convention for natural powers is $0^0=1$.

## Sources

- K. Conrad, [*Separability*](https://kconrad.math.uconn.edu/blurbs/galoistheory/separable1.pdf), PDF of 21 March 2025, Theorem A.1 and proof, p. 10, for the degree of the separable polynomial obtained from an irreducible by removing a maximal characteristic-power substitution. The choice-based definition over a semiring is the one in Mathlib.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Polynomial.HasSeparableContraction.degree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/SeparableDegree.lean#L64 "Polynomial.HasSeparableContraction.degree").
