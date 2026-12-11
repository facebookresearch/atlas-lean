# Splitting over the coefficient semiring

Let $R$ be a unital semiring and $f\in R[X]$. The polynomial $f$ **splits over $R$** if it can be written as a finite ordered product in which each factor is either a constant from $R$ or has the form $X+a$ with $a\in R$.

The product may be empty, representing $1$. Zero is allowed among the constants. The order in this definition matters when multiplication in $R$ is not commutative; no additive inverse is used.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), opening of “Algebraically closed fields,” p. 25, and “Splitting fields,” p. 28, for field coefficients. The semiring definition here uses ordered products.
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, [Field Extensions, definition of splitting](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/fields.xml#L952-L964), for nonconstant polynomials over a field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Splits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Splits.lean#L36 "Polynomial.Splits").
