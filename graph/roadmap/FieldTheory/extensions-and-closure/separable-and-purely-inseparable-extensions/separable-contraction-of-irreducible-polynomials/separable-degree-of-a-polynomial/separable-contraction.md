# A separable contraction reverses an exponent substitution

Let $R$ be a commutative semiring, let $q$ be a natural number, and let $f,g\in R[X]$. Call $g$ a **separable contraction of $f$ at $q$** if both of the following hold:

1. The polynomial $g$ is separable: there are $u,v\in R[X]$ with $ug+vg'=1$, where $g'$ is its formal derivative.
2. For some natural number $m$, the polynomial identity $f(X)=g(X^{q^m})$ holds in $R[X]$.

The substitution changes the variable, not the coefficients. There is no characteristic or irreducibility assumption in this definition. Natural powers use $0^0=1$. At $q=0$, the substitution is $X\mapsto X$ when $m=0$ and $X\mapsto 1$ when $m>0$.

## Sources

- K. Conrad, [*Separability*](https://kconrad.math.uconn.edu/blurbs/galoistheory/separable1.pdf), PDF of 21 March 2025, Theorem A.1, p. 10, for the decomposition of an irreducible over a field of positive characteristic, and Theorem 2.1, pp. 1–2, for the separability test over a field. The arbitrary parameter and semiring in this definition come from the pinned declaration.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Polynomial.IsSeparableContraction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/SeparableDegree.lean#L50 "Polynomial.IsSeparableContraction").
