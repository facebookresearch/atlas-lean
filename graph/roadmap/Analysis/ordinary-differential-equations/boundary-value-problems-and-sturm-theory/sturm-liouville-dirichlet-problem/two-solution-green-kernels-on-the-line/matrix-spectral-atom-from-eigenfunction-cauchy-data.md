# The matrix spectral atom in interior Sturm–Liouville coordinates

Let $H$ be a separated self-adjoint realization in $L^2(I,dx)$ of $-d^2/dx^2+V$ on an open interval $I$ containing zero, with real locally integrable $V$; the inner product $\langle f,g\rangle=\int_I\overline{f}g\,dx$ is antilinear in its first slot. At energy $\lambda$ write $v(\lambda,x)=(c(\lambda,x),s(\lambda,x))^{\mathsf T}$ for the real solutions with initial data $(1,0)$ and $(0,1)$ at zero, in value–derivative order. Let $\mu$ be a positive Borel measure on $\mathbb R$ and $R$ a $\mu$-measurable $2\times2$ matrix function with $R\ge0$ and $\operatorname{tr}R=1$ almost everywhere for $\mu$, and write $d\Sigma=R\,d\mu$. Suppose that the forward transform $Uf(\lambda)=\int_I v(\lambda,x)f(x)\,dx$, defined on compactly supported $f\in L^2(I,dx)$, extends to a unitary map from $L^2(I,dx)$ onto $L^2(\mathbb R,R\,d\mu)$, the space of $\mathbb C^2$-valued functions with inner product $\int F^*RG\,d\mu$, and that this map carries $H$ to multiplication by $\lambda$.

If $E$ is a simple eigenvalue and $u$ is any nonzero eigenfunction for $E$, put $a=(u(0),u'(0))^{\mathsf T}$, taken on the locally absolutely continuous representatives of $u$ and $u'$. Then

$$
 \Sigma(\{E\})=R(E)\mu(\{E\})=\frac{a a^*}{\int_I |u(x)|^2\,dx}.
$$

In particular the off-diagonal entry in the first row is $u(0)\overline{u'(0)}/\|u\|_2^2$. It is the **matrix mass**, not just the trace-one density $R(E)$, that gives the kernel of the eigenprojection: $v(E,x)^{\mathsf T}\Sigma(\{E\})v(E,y)=u(x)\overline{u(y)}/\|u\|_2^2$. No isolation of $E$ from the rest of the spectrum is assumed.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Positive operator on a real or complex inner product space](../../../../operator-theory/bounded-operators/positive-operator-hilbert.md)

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Orthogonal projection onto the line of a unit vector](../../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Expansion

Attach the interior-pair unitary spectral transform of Teschl, §9.6, Lemma 9.28, (9.97)–(9.101), pp. 245–246, including the matrix-weighted norm and intertwining with multiplication by the spectral variable.

A good expansion also links:

- A page defining a separated self-adjoint realization of $-d^2/dx^2+V$ in $L^2(I,dx)$ for real locally integrable $V$.
- A page for uniqueness of the solution of $-y''+Vy=\lambda y$, with real locally integrable $V$, given its value and derivative at an interior point of $I$.
- A page for the matrix-weighted space $L^2(\mathbb R,R\,d\mu)$ and multiplication by $\lambda$ on it.
- A page stating that, on $L^2(\mathbb R,R\,d\mu)$, the eigenspace of multiplication by $\lambda$ at $E$ is the range of multiplication by $\mathbf 1_{\{E\}}$, an orthogonal projection.
- A page stating that conjugating the orthogonal projection onto a closed subspace by a unitary map gives the orthogonal projection onto the image subspace.
- A page stating that a Hermitian matrix is determined by its quadratic form.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=261), AMS Graduate Studies in Mathematics 157 (2014), §9.6, for the definitions and conventions used here, specialized to $p=r=1$: the interior-pair normalization of the solutions at a base point inside the interval, the forward transform, the matrix spectral measure with its matrix-weighted inner product, and the unitarity of the transform with its intertwining of $H$ and multiplication by the spectral variable, Lemma 9.28, (9.97)–(9.101), pp. 245–246; and the setting of Problem 9.15, printed p. 249, where the matrix mass at an eigenvalue is posed as an exercise, with the ordinary derivative at zero and the unweighted spatial norm used here. The main result is derived here.
