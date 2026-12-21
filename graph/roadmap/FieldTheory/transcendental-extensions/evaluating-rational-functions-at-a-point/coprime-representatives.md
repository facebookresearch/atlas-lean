# The normalized numerator and denominator are coprime

Let $K$ be a field and $r\in K(X)$. Let $N_r,D_r\in K[X]$ be its normalized numerator and monic denominator, using $0/1$ for the zero function. They are coprime in $K[X]$: there exist polynomials $U,V\in K[X]$ such that

$$U N_r+V D_r=1.$$

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), proof of Lemma 9.24, p. 118, for writing a nonconstant rational function in relatively prime polynomial terms. The pinned statement includes constants and zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RatFunc.isCoprime_num_denom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Basic.lean#L978 "RatFunc.isCoprime_num_denom").
