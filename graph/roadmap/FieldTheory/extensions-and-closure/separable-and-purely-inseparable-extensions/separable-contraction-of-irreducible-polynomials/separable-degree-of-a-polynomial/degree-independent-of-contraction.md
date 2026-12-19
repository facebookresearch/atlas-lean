# Any separable contraction computes the same degree over a field

Let $K$ be a field, and take $q$ to be its exponential characteristic: $q=1$ in characteristic zero and $q=p$ in positive characteristic $p$. Suppose $f\in K[X]$ admits a separable contraction at $q$ and write $d$ for the natural degree of its chosen contraction. For every separable $g\in K[X]$ with $f(X)=g(X^{q^m})$ for some natural $m$, one has

$$\operatorname{natdeg}(g)=d.$$

Thus the number $d$ does not depend on which contraction was chosen. The assertion concerns degrees and does not require $f$ to be irreducible.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Polynomial.IsSeparableContraction.degree_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/SeparableDegree.lean#L123 "Polynomial.IsSeparableContraction.degree_eq").
