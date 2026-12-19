# The subsemiring of polynomials that lift

Let $f:R\to S$ be a unital homomorphism of semirings, not necessarily commutative. Write $f_*:R[X]\to S[X]$ for the map that applies $f$ to the coefficients and leaves $X$ fixed. The **subsemiring of polynomials that lift through $f$** is the image of $f_*$. Its underlying set consists of the polynomials $p\in S[X]$ for which $p=f_*(q)$ for some $q\in R[X]$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §1, (1.3), p. 2, for the displayed polynomial mapping formula over commutative rings, here with the variable mapped to the variable. The pinned construction takes the image as a subsemiring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.lifts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Lifts.lean#L60 "Polynomial.lifts").
