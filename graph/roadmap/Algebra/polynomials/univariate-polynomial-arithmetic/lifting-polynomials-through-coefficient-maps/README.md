# Lifting polynomials through coefficient maps

Let $f:R\to S$ be a unital homomorphism of semirings, not necessarily commutative. Write $f_*:R[X]\to S[X]$ for the map that applies $f$ to the coefficients and leaves $X$ fixed. The **subsemiring of polynomials that lift through $f$** is the image of $f_*$. Its underlying set consists of the polynomials $p\in S[X]$ for which $p=f_*(q)$ for some $q\in R[X]$.

## Idea

The variable is unchanged by the coefficient map. A lift therefore exists precisely when each coefficient has a preimage; the more refined lifting questions ask what can be preserved when choosing those preimages.

Related reading: [Polynomials in one variable over a semiring](../polynomial-ring.md).

## Statements

- [The subsemiring of polynomials that lift](image-subsemiring.md)
- [Polynomial evaluation along successive coefficient maps](evaluation-along-successive-coefficient-maps.md)
- [A polynomial lifts exactly when all its coefficients lift](coefficient-test.md)
- [Surjective coefficient maps lift every polynomial](surjective-coefficients.md)
- [A lift with the same nonzero coefficient positions](same-support.md)
- [A monic lift with the same natural degree](monic-lift.md)
- [Evaluation after mapping the coefficients and the argument](evaluating-after-mapping-coefficients.md)

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §1, (1.3), p. 2, and Exercise (1.7), p. 4.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [proof of Lemma 10.114.1 (Tag 00OP)](https://stacks.math.columbia.edu/tag/00OP), for choosing a monic lift, of unchanged degree, of a minimal polynomial over an intermediate residue field.
