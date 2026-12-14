# The places of degree one of $K(x)$

Over any field $K$, a place of the rational function
field $K(x)$ of degree one is the zero of $x - a$ for some $a \in K$
(`AlgebraicCurve.RationalFunctionField.placeOfPoint`) or the place at infinity
(`AlgebraicCurve.RationalFunctionField.placeInfty`).

The proof: a finite place, at a prime $(p)$ of $K[x]$, has degree `natDegree p`
(`AlgebraicCurve.RationalFunctionField.deg_ofHeightOneSpectrum`), so $p$ has degree one and a root.

## Sources

- H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics 254, Springer, 2009, Section 1.2 ("The Rational Function Field").
