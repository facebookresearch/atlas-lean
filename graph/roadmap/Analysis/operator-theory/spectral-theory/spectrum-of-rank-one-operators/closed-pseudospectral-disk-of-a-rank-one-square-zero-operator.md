# Closed pseudospectral disk of a rank-one square-zero operator

Let $T$ be a bounded rank-one operator on a complex Hilbert space with $T^2=0$, and write $a=\|T\|>0$. Its spectrum is $\{0\}$, and for $z\in\mathbb C\setminus\{0\}$,

$$
\|(T-zI)^{-1}\|=\frac{2}{\sqrt{a^2+4|z|^2}-a}.
$$

For every $\varepsilon>0$ the closed $\varepsilon$-pseudospectrum is

$$
\sigma(T)\cup\{z\notin\sigma(T):\|(T-zI)^{-1}\|\ge 1/\varepsilon\}
=\{z\in\mathbb C:|z|\le\sqrt{\varepsilon(a+\varepsilon)}\}.
$$

The norm equals $1/\varepsilon$ on the boundary circle. The radius is asymptotic to $\sqrt{a\varepsilon}$ as $\varepsilon\downarrow0$.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Pseudospectrum](../../../numerical-analysis/discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/stability-of-finite-difference-schemes/pseudospectrum.md): the spectrum is included separately. Reversing the sign of the shifted operator negates its inverse without changing the norm.
- [Relative error of smaller order](../../../asymptotic-analysis/asymptotic-equivalence/relative-error-of-smaller-order.md): the ratio of the radius to $\sqrt{a\varepsilon}$ is $\sqrt{1+\varepsilon/a}$.

## Proof depends on

- [Rank-one square-zero resolvent block](rank-one-square-zero-resolvent-block.md): the inverse acts by $-z^{-2}B$ on a two-dimensional subspace, where $B=\begin{pmatrix}z&a\\0&z\end{pmatrix}$, and by $-1/z$ on its orthogonal complement.
- [The spectral norm is the largest singular value](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md): $B^*B$ has trace $2|z|^2+a^2$ and determinant $|z|^4$, so the largest singular value of $B$ is $(\sqrt{a^2+4|z|^2}+a)/2$.
- [Orthogonal decomposition and best approximation along an orthonormal family](../../../hilbert-spaces/separable-hilbert-spaces/orthogonal-decomposition-along-an-orthonormal-family.md): the norm $b=\|B\|/|z|^2$ of the inverse on the plane is at least $1/|z|$. Adding squared norms on the two orthogonal summands bounds the full norm above by $b$, even if the complement is zero.

## Sources

The resolvent norm on the full Hilbert space, the closed disk including its boundary, and the radius asymptotic are derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), (2.69)–(2.71), printed p. 83 (not read; unverified): the resolvent convention only.
- F. Gong, O. Meyerson, J. Meza, M. Stoiciu and A. Ward, *Explicit bounds for the pseudospectra of various classes of matrices and operators*, Involve 9 (2016), 517–540, Proposition 3.1 and (3-1), pp. 523–524, and Definition 2.1, p. 518 (not read; unverified): the open disk for a nondiagonalizable two-dimensional block under the strict convention.
