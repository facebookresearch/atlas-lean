# Specializing a transcendental generator at an element of another algebra

Let $R$ be a commutative ring with identity and $S$ a unital $R$-algebra whose multiplication need not commute. Suppose $s\in S$ is transcendental over $R$, meaning that no nonzero polynomial in $R[X]$ vanishes at $s$. Let $T$ be a commutative $R$-algebra and $c\in T$. The **specialization at $c$** is the $R$-algebra map $R[s]\to T$ defined by sending $p(s)$ to $p(c)$ for the unique representing polynomial $p\in R[X]$. Coefficients are sent to $T$ by its structure map. There is no transcendence requirement on $c$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, §1, (1.3), p. 2, for polynomial evaluation into a commutative target after choosing the image of the indeterminate.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), §9, Remark 9.2, p. 113, for representing elements of the generated subring by polynomials in an independent generator in the field case.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.adjoin.evalOfTranscendental](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Adjoin/Polynomial/Transcendental.lean#L89 "Algebra.adjoin.evalOfTranscendental").
