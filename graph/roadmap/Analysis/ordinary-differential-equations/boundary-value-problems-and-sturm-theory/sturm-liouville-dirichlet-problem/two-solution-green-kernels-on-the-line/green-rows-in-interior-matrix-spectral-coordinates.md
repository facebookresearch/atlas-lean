# Green rows in interior matrix spectral coordinates

Let $A$ be a separated self-adjoint realization of $\tau f=r^{-1}(-(pf')'+qf)$ on $I=(a,b)$ in $L^2(I,r\,dx)$, where $p,r>0$ almost everywhere and $1/p,q,r$ are real and locally integrable. Use the locally absolutely continuous representatives of solutions and of their quasi-derivatives $f^{[1]}=pf'$. At a fixed interior point $x_0$, normalize two solutions $c(\lambda,\cdot),s(\lambda,\cdot)$ of $\tau f=\lambda f$ by the respective data $(f,f^{[1]})(x_0)=(1,0),(0,1)$, and write $v=(c,s)^{\mathsf T}$.

Use the unitary spectral transform $U$ with real forward kernel $v(\lambda,y)$ against $r(y)\,dy$. Its target is the matrix-weighted space with squared norm $\int F^*R F\,d\mu$, where $R$ is positive semidefinite with trace one $\mu$-almost everywhere. Let $G(z,x,y)$ be the canonical Green kernel of $(A-zI)^{-1}$ relative to $r(y)\,dy$. For each $z\in\rho(A)$ and each fixed $x\in I$,

$$U[G(z,x,\cdot)](\lambda)=\frac{v(\lambda,x)}{\lambda-z},\qquad U[G^{[1]}_x(z,x,\cdot)](\lambda)=\frac{v^{[1]}(\lambda,x)}{\lambda-z}.$$

Here $G_x^{[1]}$ is the first-coordinate quasi-derivative on either side of $y=x$; its value at that singleton is immaterial. These are identities in the matrix-weighted space, modulo vectors of zero seminorm. They need not be componentwise identities for arbitrary representatives when $R$ has a null direction.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): use the self-adjoint realization on its operator domain and the inverse of its resolvent shift.
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): take the solution values and quasi-derivatives at interior points using their locally absolutely continuous representatives.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the spatial row is taken in the square-integral space for the weight $r$.
- [Positive operator on a real or complex inner product space](../../../../operator-theory/bounded-operators/positive-operator-hilbert.md): positivity of the matrix density makes the integrated quadratic expression a seminorm before the null-space quotient.

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md): in spectral coordinates the resolvent acts by the scalar reciprocal on both entries, not by matrix inversion of the density.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): compactly supported spectral test vectors can be paired against the rows in the matrix-weighted Hilbert space. Equality of the pairings identifies an element of the quotient rather than a particular vector representative.

## Expansion

Attach the interior-pair spectral transform of Lemma 9.28, (9.97)–(9.101), pp. 245–246, built from the spectral mapping of Lemma 9.13, p. 232, together with a proof that it intertwines the operator with multiplication by $\lambda$ and has the inverse (9.101), which are posed as an exercise in the proof of Lemma 9.28, p. 246. Also attach the tested resolvent pairing in the proof of Lemma 9.29, p. 247, including the fixed-point continuity and first-coordinate quasi-derivative passage referred to Lemma 9.15, (9.59), p. 236.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=259), AMS Graduate Studies in Mathematics 157 (2014), §9.6, Lemma 9.29, (9.106), p. 247. The interior fundamental pair and matrix-weighted transform are (9.97)–(9.101), pp. 245–246. The proof invokes the row-pairing argument of Lemma 9.15, (9.58)–(9.59), p. 236.
