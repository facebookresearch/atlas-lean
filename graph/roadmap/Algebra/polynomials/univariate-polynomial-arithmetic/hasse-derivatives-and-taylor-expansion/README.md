# Hasse derivatives and Taylor expansion

Hasse derivatives describe how the coefficients of a polynomial change when its variable is translated. Their definition uses binomial coefficients, without dividing by factorials.

## Coefficients and monomials

- [Hasse differentiation of order $k$](definition.md)
- [The Hasse derivative of a monomial](monomials.md)
- [Reading an individual coefficient of a Hasse derivative](coefficients.md)

## Degree and vanishing

- [The degree of a Hasse derivative](degree-of-a-hasse-derivative/README.md)

## Operations

- [Comparing repeated ordinary differentiation with a Hasse derivative](iterated-ordinary-derivative.md)
- [Composing two Hasse derivatives](composition.md)
- [The product rule for Hasse differentiation](product-rule.md)

## Distinct roots

- [Five roots for a Casas–Alvero counterexample](five-roots-for-a-casas-alvero-counterexample/README.md)

## Common factors

- [Common factors with Hasse derivatives](common-factors-with-hasse-derivatives/README.md)

## Expansion about a point

- [Cyclotomic polynomial derivatives at one](cyclotomic-polynomial-derivatives-at-one/README.md)
- [The polynomial shift is the Taylor shift](../../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift-eq-taylor.md)
- [A Taylor shift preserves polynomial degree](degree-of-a-taylor-shift.md)
- [The inverse of a Taylor shift](inverse-of-a-taylor-shift.md)
- [Detecting the zero polynomial by Hasse derivatives at one point](vanishing-at-one-point.md)
- [Evaluating polynomials at nilpotent increments](evaluating-polynomials-at-nilpotent-increments/README.md)

## Cards

- [Coefficients of the formal derivative](coefficients-of-the-formal-derivative/README.md)

## Sources

- Felix Fontein, *The Hasse derivative*, 12 August 2009, Definition and Theorem, assertions 2–4 and 6–7. (not read; unverified)
- Elena Grigorescu (lecture), Enver Aman (notes), [*CS 860: Topics in Coding Theory, Lecture 18*](https://cs.uwaterloo.ca/~elena-g/CS860-FT25/lec18.pdf), 10 November 2025, §4, Definition 6 and Proposition 7, p. 3.
- Pinned Mathlib: the finite binomial formula is [Polynomial.hasseDeriv_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/HasseDeriv.lean#L62 "Polynomial.hasseDeriv_apply"); the translated coefficients are [Polynomial.taylor_coeff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Taylor.lean#L67 "Polynomial.taylor_coeff").
