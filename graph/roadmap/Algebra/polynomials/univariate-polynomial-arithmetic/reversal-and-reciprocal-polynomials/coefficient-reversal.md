# Reversing the coefficients of a polynomial

Let $R$ be a unital semiring and $f=\sum_{i=0}^{d}a_iX^i\in R[X]$, where $d$ is the largest exponent with nonzero coefficient if $f\ne0$, and $d=0$ if $f=0$. The **reversal** of $f$ is the polynomial

$$\operatorname{rev}(f)=\sum_{i=0}^{d}a_iX^{d-i}.$$

The coefficient list is reversed through the polynomial’s own degree, not through a separately chosen upper bound. In particular, the definition gives zero for the zero polynomial.

## Sources

- Michael Filaseta, [*An Example Concerning the Irreducibility of $x^n+g(x)$*](https://people.math.sc.edu/filaseta/seminars/MSRI2002/MSRILecture12002.pdf), MSRI 2002, Lecture 1, p. 1, “Definitions and Notation,” for the reciprocal of a nonzero complex polynomial.
- Zhengjun Cao and Hanyue Cao, [*Note on fast division algorithm for polynomials using Newton iteration*](https://arxiv.org/pdf/1112.4014v1), arXiv:1112.4014v1 (2011), §2, p. 2, for reversal through the degree of a nonzero polynomial over a commutative ring. The unital-semiring setting and the choice of reversal length zero for the zero polynomial are the conventions of this page.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.reverse](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Reverse.lean#L216 "Polynomial.reverse").
