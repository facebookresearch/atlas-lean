# A multiplication operator on the real line with dense rational eigenvalues

On $H=L^2(\mathbb R,dx;\mathbb C)$, choose a bijection $j\mapsto q_j$ from $\mathbb Z$ onto $\mathbb Q$. Let $m(x)=q_j$ for $x\in I_j=(j,j+1]$. Define the multiplication operator by

$$D(A)=\{f\in H:mf\in H\},\qquad Af=mf.$$

Then $A$ is self-adjoint and its point spectrum is exactly $\mathbb Q$, dense in the real line. Each eigenvalue comes from an interval on which the multiplier is constant.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): both the input and its product with the measurable step function must be square integrable; equality is almost everywhere.
- [Eigenspace of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md): here the point spectrum consists of the $z\in\mathbb C$ for which $Af=zf$ has a nonzero solution in $D(A)$.
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): the adjoint $A^*$ and self-adjointness of $A$.

## Proof depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md)
- [Lebesgue measure of a half-open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md)
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)

## Related topics

- [Eigenvalues of a multiplication operator on $L^2$, measurable multiplier](../../integral-and-multiplication/multiplication-operators-on-l/has-eigenvalue-lp-mul-clm-iff-of-measura.md): the level-set characterization there is stated for an essentially bounded multiplier; the present step function is unbounded.

## Expansion

A good expansion links:

- a page showing that multiplication by a real measurable function $m$ on its maximal domain $\{f\in L^2:mf\in L^2\}$ is densely defined and self-adjoint, also for unbounded $m$;
- a page showing that, for such an operator, $z$ is an eigenvalue exactly when $\{m=z\}$ has positive measure, with eigenspace the functions vanishing almost everywhere off that set;
- a page for the density of $\mathbb Q$ in $\mathbb R$;
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md) and [Eigenvalues of a multiplication operator on $L^2$, measurable multiplier](../../integral-and-multiplication/multiplication-operators-on-l/has-eigenvalue-lp-mul-clm-iff-of-measura.md), the essentially bounded case.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=129), AMS Graduate Studies in Mathematics 157 (2014), Chapter 3, Problem 3.12, printed p. 117, for the setting: constructing a multiplication operator on the real-line $L^2$ space with dense point spectrum is posed there as an exercise. The main result is derived here.
