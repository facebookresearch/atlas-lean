# Deterministic support-projection bound for the ER-SpUD objective

Let $n,p$ be positive integers, let $X\in\mathbb R^{n\times p}$, and let $b,z\in\mathbb R^n$ satisfy $b^\top z=1$. Let $J=\{i\in\{1,\ldots,n\}:b_i\ne0\}$ and let $S$ consist of those $j\in\{1,\ldots,p\}$ for which $X_{ij}\ne0$ for at least one $i\in J$. Write $X_S$ for the submatrix of columns indexed by $S$. Let $z_0$ agree with $z$ on $J$ and be zero off $J$, and put $z_1=z-z_0$. Then

$$
\|z^\top X\|_1\ge \|z_0^\top X\|_1+\|z_1^\top X\|_1-2\|z_1^\top X_S\|_1.
$$

Here $\|u\|_1$ is the sum of the absolute values of the entries of $u$, with the empty sum equal to zero.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. A. Spielman, H. Wang, and J. Wright, “Exact Recovery of Sparsely-Used Dictionaries,” Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), PMLR 23, published proceedings version, Section 7, equation (6), p. 37.9. https://proceedings.mlr.press/v23/spielman12.html
