# The inverse-root series varies holomorphically

Let E be a complex Banach space, U⊂C open, and R:U→L(E) operator-norm holomorphic, with ||R(z)||<1 for every z∈U. Then z↦B(R(z)) is operator-norm holomorphic.

## Proof sketch

A local norm-convergent Cauchy power series for R gives a locally continuous and bounded derivative. Near any parameter choose rho<1 bounding ||R|| and a finite bound for ||R_prime||. The derivative of R^n is the ordered sum of n terms R^j R_prime R^(n-1-j), with norm at most n rho^(n-1)||R_prime||. Both series converge uniformly locally; the general derivative-limit theorem differentiates their sum.

## Depends on

- [The norm-convergent inverse-root operator series](operator-inverse-root-series.md)
- [Holomorphic bounded-operator families](../bounded-holomorphy-and-graph-models/bounded-holomorphic-operator-family.md)

## Proof depends on

- [The inverse-root coefficients are positive and bounded by one](inverse-root-coefficient-bounds.md)
- [Uniform derivative convergence for normed-space-valued functions](../../../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Sources

- Tosio Kato, Perturbation Theory for Linear Operators, corrected second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), I §4.6 equations (4.38)–(4.40), printed p. 33; II §4.2 Remark 4.4/formula (4.18), printed p. 102; explicit operator-norm differentiation of the read series.
