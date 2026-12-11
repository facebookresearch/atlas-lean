# Lifting polynomials through coefficient maps

A coefficient homomorphism keeps the variable fixed and may identify coefficients. The lifting problem starts with a polynomial over the target and asks for a polynomial over the source that maps to it. When a lift exists, one may also ask for a lift with prescribed support or a monic lift. These are questions about coefficients, not about lifting a root or lifting a factorization.

## Image of the coefficient map

- [The subsemiring of polynomials that lift](image-subsemiring.md)
- [A polynomial lifts exactly when all its coefficients lift](coefficient-test.md)
- [Surjective coefficient maps lift every polynomial](surjective-coefficients.md)

## Choosing a lift

- [A lift with the same nonzero coefficient positions](same-support.md)
- [A monic lift with the same natural degree](monic-lift.md)

## Related article

- [Polynomials in one variable over a semiring](../polynomial-ring.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §1, (1.3), p. 2, and Exercise (1.7), p. 4.
- The Stacks Project, *Algebra*, [proof of the lemma on the dimension of affine space](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L27668-L27682), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, for the monic lift of a residue-field minimal polynomial.
