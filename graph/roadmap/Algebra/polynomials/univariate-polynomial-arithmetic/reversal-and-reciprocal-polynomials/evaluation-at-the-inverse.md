# Evaluating a reversal at the inverse of a unit

Let $R$ be a unital semiring, $S$ a commutative unital semiring, and $\varphi:R\to S$ a unital semiring homomorphism. Let $u$ be a unit of $S$. For $f\in R[X]$, write $f_\varphi$ for the polynomial obtained by applying $\varphi$ to the coefficients. Then

$$(\operatorname{rev}(f))_\varphi(u^{-1})\,u^{d(f)}=f_\varphi(u),$$

where $d(f)$ is the natural degree of **the original polynomial**, set to zero when $f=0$. Reversal takes place before mapping the coefficients.

## Sources

- Michael Filaseta, [*An Example Concerning the Irreducibility of $x^n+g(x)$*](https://people.math.sc.edu/filaseta/seminars/MSRI2002/MSRILecture12002.pdf), MSRI 2002, Lecture 1, p. 1, “Definitions and Notation,” for reciprocal evaluation of a nonzero complex polynomial with unchanged coefficients. The displayed identity allows an arbitrary coefficient map into a commutative semiring and requires only that the evaluation point be a unit.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.eval₂_reverse_mul_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L330 "Polynomial.eval₂_reverse_mul_pow").
