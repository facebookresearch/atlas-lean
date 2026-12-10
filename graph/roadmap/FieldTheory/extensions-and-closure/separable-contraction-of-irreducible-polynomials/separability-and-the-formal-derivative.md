# Coprimality test for polynomial separability

For a polynomial $f\in R[X]$ over a commutative semiring $R$ with identity, let $f'$ denote its formal derivative. Then $f$ is separable exactly when $f$ and $f'$ are coprime in the Bézout sense: there are $a,b\in R[X]$ with

$$
a f+b f'=1.
$$

Over a field, this condition is $\gcd(f,f')=1$, using the monic gcd for a pair that is not identically zero and $\gcd(0,0)=0$.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 2, Proposition 2.21 and Definition 2.22, pp. 32–33, for field coefficients.
- K. Conrad, [*Separability*](https://kconrad.math.uconn.edu/blurbs/galoistheory/separable1.pdf), PDF of 21 March 2025, Definition 1.1 and Theorem 2.1, pp. 1–2, for the test over a field.
- Pinned Mathlib: [Polynomial.separable_def](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L44 "Polynomial.separable_def").
