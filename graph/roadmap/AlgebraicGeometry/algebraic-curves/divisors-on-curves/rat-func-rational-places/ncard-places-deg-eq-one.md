# The rational places of $\mathbb{F}_q(x)$

For a finite field $K$ with $q$ elements, the
rational function field $K(x)$ has exactly $q + 1$ places of degree one.

The declaration gives only this count. Its proof identifies the places as the zero of $x - a$ for
each $a \in K$ (`AlgebraicCurve.RationalFunctionField.placeOfPoint`) and the place at infinity
(`AlgebraicCurve.RationalFunctionField.placeInfty`), but the theorem states neither this
classification nor the correspondence with the points of the projective line.

This is the standard description of the places of $K(x)$: H. Stichtenoth, *Algebraic Function
Fields and Codes*, 2nd ed., Graduate Texts in Mathematics 254, Springer, 2009, Section 1.2 ("The
Rational Function Field").
