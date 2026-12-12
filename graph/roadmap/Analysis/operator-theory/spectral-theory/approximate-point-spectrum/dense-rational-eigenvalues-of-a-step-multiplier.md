# A multiplication operator on the real line with dense rational eigenvalues

On $H=L^2(\mathbb R,dx;\mathbb C)$, choose a bijection $j\mapsto q_j$ from $\mathbb Z$ onto $\mathbb Q$. Let $m(x)=q_j$ for $x\in I_j=(j,j+1]$. Define the multiplication operator by

$$D(A)=\{f\in H:mf\in H\},\qquad Af=mf.$$

Then $A$ is self-adjoint and its point spectrum is exactly $\mathbb Q$, dense in the real line. No change from Lebesgue measure to an atomic measure is involved: each eigenvalue comes from an interval on which the multiplier is constant.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): both the input and its product with the measurable step function must be square integrable; equality is almost everywhere.
- [Eigenspace of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md): here the point spectrum consists of the $z\in\mathbb C$ for which $Af=zf$ has a nonzero solution in $D(A)$.

## Proof depends on

- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): functions supported on finitely many $I_j$ lie in the domain and form a dense subspace by truncation. The real multiplier makes $A$ symmetric. If $g$ is in the adjoint domain with adjoint value $h$, testing on arbitrary $L^2$ functions supported on $I_j$ gives $h=q_jg$ almost everywhere there. The countable partition then gives $mg=h\in H$, proving $g\in D(A)$ and equality of the operators.
- [Lebesgue measure of a half-open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md): each $I_j$ has measure one. Its indicator $e_j$ is a unit domain vector with $Ae_j=q_je_j$. Conversely $(m-z)f=0$ forces $f$ to vanish on every interval whose value differs from $z$. For $z\notin\mathbb Q$ those intervals cover the line, so $f=0$ in $H$. For $z=q_j$ the eigenspace consists exactly of the $L^2$ functions supported on $I_j$ up to null sets.
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): the squared residual at a real $r$ on $e_j$ has integral $|q_j-r|^2$ over this unit interval. In particular, for irrational $r$, choose indices with $q_{j_n}=10^{-n}\lfloor 10^nr\rfloor$. Then $\|(A-rI)e_{j_n}\|<10^{-n}$, exhibiting approximation by eigenvalues and unit domain vectors without an eigenvector at $r$.

## Related topics

- [Eigenvalues of a multiplication operator on $L^2$, measurable multiplier](../../integral-and-multiplication/multiplication-operators-on-l/has-eigenvalue-lp-mul-clm-iff-of-measura.md): the level-set characterization there is stated for an essentially bounded multiplier; the present step function is unbounded.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=129), AMS Graduate Studies in Mathematics 157 (2014), Chapter 3. Constructing a multiplication operator on the real-line $L^2$ space with dense point spectrum is posed as an exercise in Problem 3.12, printed p. 117. The interval-step function is the construction used here; compare the residual-vector test in §2.4, Lemma 2.17, p. 86.
