# The coefficient gcd of an iterated additive coboundary

If u_k(d) is the gcd of the coefficients of δ^k(x^d), d≥k, then its p-adic valuation is
max(0,ceil((k−σ_p(d))/(p−1))), where σ_p(d) is the base-p digit sum.

Here p is prime and d,k are integers with d>=k>=1, the positive-arity range of the source cubical operator.

## Proof sketch

The coefficients are multinomial coefficients associated to nonempty subsets. Their
p-adic valuations count carries in base-p addition. Minimize that carry count among
partitions into k positive parts, obtaining the displayed ceiling formula.

## Depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Sources

- M. Ando, M. J. Hopkins and N. P. Strickland, Elliptic spectra, the Witten genus and the theorem of the cube, Inventiones Mathematicae 146 (2001), 595–687 — [checked edition](https://doi.org/10.1007/s002220100175), Proposition 3.16 and its Appendix A.10 proof; Definition 3.15 fixesσ_p.

## Expansion

- Define the AHS cubical/additive cross-effect delta^k and the positive coefficient gcd u_k(d) explicitly; it is not the iteration of an ordinary cochain differential with square zero. Link the p-adic multinomial/carry formula and justify the minimum carry count as in AppendixA.10 before using the displayed valuation.
