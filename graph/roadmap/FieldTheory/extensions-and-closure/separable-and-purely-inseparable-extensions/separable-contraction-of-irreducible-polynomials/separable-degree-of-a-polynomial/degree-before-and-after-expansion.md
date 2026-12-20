# The degree before and after an exponent substitution

Let $R$ be a commutative semiring and $q\in\mathbb N$. Suppose $g\in R[X]$ is a separable contraction of $f\in R[X]$ at $q$: $g$ is separable and $f(X)=g(X^{q^j})$ for some natural $j$. Then there exists $m\in\mathbb N$ such that

$$\operatorname{natdeg}(f)=\operatorname{natdeg}(g)\,q^m.$$

Both degrees are natural numbers, with degree zero assigned to the zero polynomial. The parameter $q$ need not be prime or positive. The convention for natural powers is $0^0=1$.

## Sources

- K. Conrad, [*Separability*](https://kconrad.math.uconn.edu/blurbs/galoistheory/separable1.pdf), PDF of 21 March 2025, proof of Theorem A.1, p. 10, which uses the degree equality for an irreducible over a field of positive characteristic. The formal statement assumes a contraction but not a field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Polynomial.IsSeparableContraction.dvd_degree'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/SeparableDegree.lean#L72 "Polynomial.IsSeparableContraction.dvd_degree'").
