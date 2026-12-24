# The pseudospectral disk of a square-zero rank-one operator

Let $T$ be a bounded rank-one operator on a separable complex Hilbert space, with $T^2=0$. Write $a=\|T\|>0$. Its spectrum is $\{0\}$, and for $z\ne0$ the exact resolvent norm is

$$
\|(T-zI)^{-1}\|=\frac{2}{\sqrt{a^2+4|z|^2}-a}.
$$

Consequently, for every $\varepsilon>0$ its **closed** $\varepsilon$-pseudospectrum is the disk

$$
\{z\in\mathbb C: |z|\le\sqrt{\varepsilon(a+\varepsilon)}\}.
$$

The disk includes its boundary; its radius is asymptotic to $\sqrt{a\varepsilon}$ as $\varepsilon\downarrow0$.

## Depends on

- [Pseudospectrum](../../../numerical-analysis/discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/stability-of-finite-difference-schemes/pseudospectrum.md)
- [Spectrum of $x \mapsto f(x)\,y$ when $f(y) = 0$](spectrum-smul-right-of-apply-eq-zero.md)

## Proof depends on

- [Square of the operator $x \mapsto f(x)\,y$](smul-right-mul-self.md)
- [The spectral norm is the largest singular value](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md)

## Expansion

A good expansion links:

- a page stating that a rank-one operator with $T^2=0$ has the form $x\mapsto a\langle f,x\rangle e$ with $e,f$ orthonormal and $a=\|T\|$;
- a page stating that for $T^2=0$ and $z\ne0$ the resolvent is $(T-zI)^{-1}=-z^{-1}I-z^{-2}T$;
- a page stating that an operator preserving a closed subspace and its orthogonal complement has norm the larger of the norms of its two restrictions;
- a page computing the operator norm of the $2\times2$ matrix $\begin{pmatrix}z&a\\0&z\end{pmatrix}$ for real $a>0$;
- [Pseudospectrum](../../../numerical-analysis/discretization-of-differential-equations/finite-difference-and-finite-volume-schemes/stability-of-finite-difference-schemes/pseudospectrum.md);
- [Spectrum of $x \mapsto f(x)\,y$ when $f(y) = 0$](spectrum-smul-right-of-apply-eq-zero.md);
- [Square of the operator $x \mapsto f(x)\,y$](smul-right-mul-self.md);
- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md);
- [Hilbert projection theorem](../../../hilbert-spaces/hilbert-projection-theorem/README.md);
- [The spectral norm is the largest singular value](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/op-norm-eq-singular-values-zero.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), (2.69)–(2.71), printed p. 83: the resolvent convention.

- F. Gong, O. Meyerson, J. Meza, M. Stoiciu and A. Ward, *Explicit bounds for the pseudospectra of various classes of matrices and operators*, Involve 9 (2016), 517–540, Proposition 3.1 and (3-1), pp. 523–524. Their computation gives the open disk for a nondiagonalizable two-dimensional block under the strict resolvent convention of Definition 2.1, p. 518.

The reduction to the two-dimensional block with scalar resolvent bound on its complement, the displayed expression for the resolvent norm and inclusion of the boundary in the closed convention are derived here.
