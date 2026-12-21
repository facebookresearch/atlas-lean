# Scaling a polynomial through its coefficients

Let $R$ be a unital semiring, $p=\sum_i a_iX^i\in R[X]$ and $s\in R$. Put $d=\deg(p)$ when $p\ne0$ and $d=0$ otherwise. The polynomial obtained by **scaling the roots by $s$** is defined as

$$S_s(p)=\sum_{i\,\in\,\operatorname{supp}(p)}(a_i s^{d-i})X^i.$$

Here the support consists of the indices of nonzero coefficients. The power of $s$ multiplies the coefficient on the right. This definition permits a noncommutative semiring and does not divide by $s$.

## Sources

- Andreas Gathmann, [*Algebraic Geometry*](https://agag-gathmann.math.rptu.de/class/alggeom-2021/alggeom-2021.pdf), TU Kaiserslautern notes 2021/22, Construction 6.25(b), p. 50, for the coefficient formula of a nonzero polynomial over a field, in one variable, with the homogenizing parameter specialized to $s$.
- Jacob Campbell, Rafael Morales and Daniel Perales, [*Even Hypergeometric Polynomials and Finite Free Commutators*](https://arxiv.org/pdf/2502.00254v1), arXiv:2502.00254v1 (2025), §2.1, Notations 2.1–2.2, pp. 3–4, for dilation of a monic complex polynomial by a nonzero scalar. The semiring definition uses coefficients and also applies to zero scalars.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.scaleRoots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/ScaleRoots.lean#L34 "Polynomial.scaleRoots").
