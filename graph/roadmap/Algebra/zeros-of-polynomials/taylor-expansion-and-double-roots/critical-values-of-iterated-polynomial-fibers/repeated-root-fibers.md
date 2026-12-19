# Which fibers of a polynomial have a repeated root?

Let $K$ be a perfect field and $\psi\in K[X]$ a nonconstant polynomial with $\psi'\ne0$. For $\beta\in\overline K$, the following are equivalent:

- $\beta$ is a critical value of $\psi$.
- $\psi(X)-\beta$ has a multiple root in $\overline K$.
- $\beta$ is a root of the polynomial in $t$ given by $\operatorname{disc}_X(\psi(X)-t)$.

A repeated root in the second condition is a point $r$ satisfying both $\psi(r)=\beta$ and $\psi'(r)=0$. The discriminant is taken with respect to $X$, not $t$.

## Depends on

- [Critical points and critical values of a polynomial](critical-values.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closure-existence.md)
- [Double root criterion](../eval-and-derivative-eval-eq-zero-iff.md)

## Proof depends on

- [Double root criterion in divisibility form](../sq-dvd-iff-eval-and-derivative-eval-eq-z.md)
- [Critical points and critical values of a polynomial](critical-values.md)

## Expansion

Combine the double-root test with the discriminant criterion for a repeated root as in Aitken–Hajir–Maire, §2.1, (2.1), p. 860.

## Related results

- [Coefficient maps preserve the resultant at fixed sizes](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-under-coefficient-maps.md)

## Sources

- W. Aitken, F. Hajir and C. Maire, [IMRN 2005, no. 14, 855–880](https://doi.org/10.1155/IMRN.2005.855), §2.1, pp. 859–860, especially (2.1) and the equivalent tests immediately preceding it.
