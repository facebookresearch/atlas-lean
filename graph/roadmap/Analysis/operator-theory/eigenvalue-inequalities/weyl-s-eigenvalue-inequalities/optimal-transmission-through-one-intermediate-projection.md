# Optimal transmission through one intermediate projection

Fix input and output subspaces of dimension $r\ge1$ in $\mathbb C^d$. Write $E,F:\mathbb C^r\to\mathbb C^d$ for isometries onto them. After passing an input through one orthogonal projection $M$ and projecting onto the output, the transfer in these coordinates is $X=F^*ME$. There is **no renormalization** after $M$. Write $c_1\ge\cdots\ge c_r$ for the singular values of $F^*E$ (the principal cosines). For every orthogonal projection $M$ the individual transmission amplitudes obey

$$\sigma_i(X)\le h_i:=\frac{1+c_i}{2},\qquad 1\le i\le r,$$

and one orthogonal projection, of rank $r$, attains all these bounds at once: the projection onto the principal bisectors $b_i=(e_i+f_i)/\sqrt{2(1+c_i)}$, where $e_i=Eu_i$, $f_i=Fv_i$ for orthonormal bases $(u_i)$, $(v_i)$ of $\mathbb C^r$ with $\langle f_i,e_j\rangle=c_i\delta_{ij}$.

## Depends on

- [Singular values of a linear map](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-values/singular-values.md): the amplitudes $\sigma_i(X)$ and the principal cosines are singular values, decreasing and with multiplicity.

## Proof depends on

- [Upper half of Weyl's inequality for singular values](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/weyl-s-inequality-for-singular-values/singular-values-add-le.md)
- [Singular value decomposition of a complex matrix](../../../../LinearAlgebra/matrix-decompositions/singular-values-svd-and-polar-decomposition/singular-value-decomposition/singular-value-decomposition-theorem/complex-singular-value-decomposition.md)

## Expansion

A good expansion links:

- a page defining the principal cosines of two subspaces of equal dimension as the singular values of $F^*E$;
- the result that multiplying a matrix on both sides by unitaries leaves its singular values unchanged;
- the result that the singular values of a diagonal matrix with nonnegative decreasing entries are those entries.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=62), AMS Graduate Studies in Mathematics 157 (2014), (1.29), printed p. 50, and (2.5), printed p. 64, for orthogonal projections and the vector expectation convention.

The main result is derived here.
