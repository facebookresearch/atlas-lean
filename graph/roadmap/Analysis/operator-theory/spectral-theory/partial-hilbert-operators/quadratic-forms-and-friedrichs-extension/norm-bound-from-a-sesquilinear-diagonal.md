# Norm bound from the diagonal of a sesquilinear form

Let $V$ be a complex inner product space, not necessarily complete. Use the induced norm, so $\|u\|^2=\langle u,u\rangle$ for every $u\in V$. For a sesquilinear form $s:V\times V\to\mathbb C$, conjugate-linear in the first variable and linear in the second, put $q(u)=s(u,u)$. With suprema in the extended nonnegative reals, define

$$
M_s=\sup_{\|u\|=\|v\|=1}|s(u,v)|,\qquad M_q=\sup_{\|u\|=1}|q(u)|.
$$

Then $M_q\le M_s\le 2M_q$. Both suprema are zero when $V=\{0\}$.

## Depends on

- [Positive-definite real or complex inner product](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)

## Proof depends on

- [Polarization of a complex sesquilinear form](sesquilinear-diagonal-polarization.md)
- [Parallelogram law for the diagonal of a sesquilinear form](sesquilinear-diagonal-parallelogram.md)
- [Jordan–von Neumann characterization of inner-product norms](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/jordan-von-neumann-characterization.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS GSM 157 (2014), §0.3, (0.37), p. 21 (induced norm), Problems 0.22–0.23, pp. 25–26, and Theorem 0.23, (0.47), p. 23.
