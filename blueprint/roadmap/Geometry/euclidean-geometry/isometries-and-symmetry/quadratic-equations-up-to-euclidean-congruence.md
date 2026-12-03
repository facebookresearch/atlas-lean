# Euclidean congruence of quadratic equations

Fix $n\ge 1$. Write a real quadratic polynomial on Euclidean $\mathbb R^n$ as $f(x)=\langle Ax,x\rangle+2\langle b,x\rangle+c$, where $A$ is symmetric and nonzero. Two such **equations** are congruent if $g(x)=\lambda f(Ux+t)$ for some orthogonal $U$, translation vector $t$ and real $\lambda\ne0$. Reflections are allowed; dilations of the space are not. Multiplying the equation by a nonzero scalar is allowed even before changing coordinates.

Let $K=\ker A$, and let $u$ be the orthogonal projection of $b$ onto $K$. A centre is a point $a$ with $Aa=-b$. A centre exists exactly when $u=0$; in that case $c_0=f(a)$ has the same value at every centre. Write $\operatorname{spec}(A)$ for the multiset of all $n$ eigenvalues, including the zeros. Two equations are congruent exactly when they are in the same one of the following three cases and their indicated data agree:

1. **A centre with $c_0\ne0$.** The invariant is $\operatorname{spec}(A/c_0)$, with no remaining choice of scale or sign.
2. **A centre with $c_0=0$.** The invariant is $\operatorname{spec}(A)$ up to multiplication of the whole multiset by one nonzero real number.
3. **No centre.** The invariant is $\operatorname{spec}(A/\|u\|)$ up to reversing the signs of **all** eigenvalues at once. Their magnitudes cannot be rescaled.

## Proof sketch

A Euclidean motion is affine; its linear part preserves norms and hence the inner product. Writing $g(x)=\langle A'x,x\rangle+2\langle b',x\rangle+c'$, expansion gives $A'=\lambda U^{\mathsf T}AU$, $b'=\lambda U^{\mathsf T}(At+b)$ and $c'=\lambda f(t)$. To diagonalise $A$, apply simultaneous diagonalisation by congruence to $A$ and the identity matrix: the resulting basis still has identity Gram matrix and is therefore orthonormal. In this basis the quadratic form is the sum of the eigenvalues times the squared coordinates, and $\operatorname{im}A=K^\perp$. Translation therefore leaves $u$ unchanged, while the coordinate change and the equation multiplier take it to $\lambda U^{\mathsf T}u$.

If $u=0$, translating to a centre removes the linear term. Two centres differ by a vector of $K$, so give the same value $c_0$. A nonzero $c_0$ fixes the multiplier when the equation is divided by that value; if $c_0=0$ no scale is fixed. Conversely, after the indicated choice of multiplier, matching orthonormal bases of the corresponding eigenspaces identifies the two centred equations.

If $u\ne0$, first translate in $K^\perp$ to remove the component of $b$ in $K^\perp$. A further translation by $su$ changes the constant by $2s\|u\|^2$ without changing the other terms, so we can make the constant zero. Divide by $\|u\|$ and use $u/\|u\|$ as a kernel axis. Negating the equation and reflecting that axis restores the same linear term; only a common sign remains in the normalised spectrum. Conversely, if the normalised spectra for $f$ and $g$ agree up to $\varepsilon\in\{1,-1\}$, choose $\lambda=\varepsilon\|u_g\|/\|u_f\|$. Match the nonzero eigenspaces of $\lambda A_f$ and $A_g$. On their kernels choose the orthogonal identification so that $U^{\mathsf T}(u_f/\|u_f\|)=\varepsilon u_g/\|u_g\|$. This matches the linear terms as well. Undoing the translations gives a congruence of the original equations.

## Why the three normalisations differ

In case 2, $x^2$ and $2x^2$ already represent the same equation class. Conversely, $x^2+y^2=0$ and $x^2+2y^2=0$ both have the origin as their real zero set, but their spectra are not proportional. Classifying only real zero sets is a different problem. In case 3, swapping $x,y$, reflecting $z$, then negating the equation takes $x^2-2y^2+2z$ to $2x^2-y^2+2z$. In case 1 the circle of radius $r$ has normalised eigenvalues $-1/r^2,-1/r^2$, so circles of different radii cannot be congruent.

## Depends on

- [Quadratic form of a real square matrix](../../../LinearAlgebra/bilinear-and-quadratic-forms/quadratic-forms-of-real-matrices-under-congruenc/quad-form.md)
- [Orthogonal projection onto a complete subspace](../../../Analysis/hilbert-spaces/of-complete-space.md)

## Proof depends on

- [Isometries of Euclidean space are affine](isometries-of-euclidean-space/isometry-apply-eq-linear-apply-add-map-z.md)
- [Simultaneous diagonalisation by congruence](../../../LinearAlgebra/bilinear-and-quadratic-forms/simultaneous-diagonalization-by-congruence/simultaneous-diagonalization-pos-def.md)
- [The quadratic form of a symmetric matrix in an orthonormal eigenbasis](../../../LinearAlgebra/positive-definite-matrices/von-neumann-s-trace-inequality/inner-to-euclidean-lin-self-eq-sum.md)

## Sources

- [Batildo Requejo Fernández, *Geometría*, chapter X](https://matematicas.unex.es/~brequejo/GEOMETRIA%20PROYECTIVA%2C%20AFIN%20Y%20EUCLIDEA/CAPITULO%2010.pdf#page=10), Lemma 1.4 and §§2.1, 2.4, 2.6. The table on p. 176 lists the centred zero case first, the centred nonzero case second and the case without a centre third. Its second row sets the value at a centre to $-1$, giving $-A/c_0$ rather than $A/c_0$. Its third row uses a linear coefficient of magnitude one rather than two, so its quadratic coefficients are half ours, up to the same common sign.
- [Frédéric Paulin, *Cours d’agrégation : algèbre et géométrie euclidienne et hermitienne*, Definition 3.11, p. 99](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=99), takes equations up to nonzero scalar. [Theorem 3.15, pp. 108–109](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=108), gives the three families of representatives; uniqueness requires the identifications above.
