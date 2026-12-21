# Range-basis expansions of a finite-rank operator and its adjoint

Let $K$ be a bounded linear operator of finite rank on a complex separable Hilbert space $H$, with inner product linear in the second variable. Choose any orthonormal basis $e_1,\ldots,e_n$ of $\operatorname{ran}K$ and put $w_j=K^*e_j$. Then the $w_j$ are linearly independent, and for every $x\in H$,

$$Kx=\sum_{j=1}^n\langle w_j,x\rangle e_j,\qquad K^*x=\sum_{j=1}^n\langle e_j,x\rangle w_j.$$

Thus the same pairs, in opposite orders, give the rank-one summands for $K$ and $K^*$. The $w_j$ need not be orthogonal; the basis of the range was not chosen to consist of singular vectors.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): finite rank means that the image of this bounded linear map is finite dimensional.
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the Hilbert adjoint moves the operator from the second entry of the inner product to the first.

## Proof depends on

- [Orthonormal expansion in a finite span](../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/arnoldi-and-lanczos-iterations/eq-sum-inner-smul-of-mem-span.md): expand $Kx$ in its range basis and use $\langle e_j,Kx\rangle=\langle K^*e_j,x\rangle$. If $y=\sum c_j e_j$ has $K^*y=0$, then $y$ is orthogonal to every $Kx$, in particular to itself. Hence $y=0$, and all $c_j=0$.
- [Rank One](../../../operator-algebras/hilbert-c-star-modules/compact/rank-one.md): over the scalar algebra $\mathbb C$, taking the adjoint of the rank-one map $x\mapsto\langle w_j,x\rangle e_j$ exchanges $w_j$ and $e_j$. Sum these identities for the finite expansion.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=163), AMS Graduate Studies in Mathematics 157 (2014), §5.2, (5.15)–(5.16) and the intervening linear-independence assertion, printed p. 151.
