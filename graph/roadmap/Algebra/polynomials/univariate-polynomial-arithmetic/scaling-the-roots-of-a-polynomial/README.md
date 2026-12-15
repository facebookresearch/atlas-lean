# Scaling the roots of a polynomial

Let $R$ be a unital semiring, $p=\sum_i a_iX^i\in R[X]$ and $s\in R$. Put $d=\deg(p)$ when $p\ne0$ and $d=0$ otherwise. The polynomial obtained by **scaling the roots by $s$** is defined as

$$S_s(p)=\sum_{i\,\in\,\operatorname{supp}(p)}(a_i s^{d-i})X^i.$$

Here the support consists of the indices of nonzero coefficients. The power of $s$ multiplies the coefficient on the right. This definition permits a noncommutative semiring and does not divide by $s$.

## Idea

The coefficient in degree $j$ is weighted by a power indexed from the leading term. A zero scale therefore deserves its own check; for a nonzero scale, evaluation exhibits what happens to the roots.

## Statements

- [Scaling a polynomial through its coefficients](coefficient-transformation.md)
- [Root scaling preserves the degree](degree.md) — checks that scaling preserves the degree.
- [Scaling by zero keeps the leading monomial](zero-scalar.md) — explains the degenerate scale.
- [Scaling a monic linear factor](linear-factor.md) — shows the effect on one root.
- [Evaluating a scaled polynomial at a scaled argument](evaluation.md) — relates the two evaluation problems.
- [Root multiplicity under a regular scaling factor](multiplicity.md) — records how repeated roots are counted.
- [The multiset of roots after scaling by a unit](multiset-of-roots.md) — assembles the correspondence with multiplicities.

## Sources

- Jacob Campbell, Rafael Morales and Daniel Perales, [*Even Hypergeometric Polynomials and Finite Free Commutators*](https://arxiv.org/pdf/2502.00254v1), arXiv:2502.00254v1 (2025), §2.1, Notations 2.1–2.2, pp. 3–4, for dilation of complex polynomials.
- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), proof of Proposition 2.6, p. 28, for scaling a root while clearing coefficient denominators.
