# The matrix spectral atom in interior Sturm–Liouville coordinates

Let $H$ be a separated self-adjoint realization of $-d^2/dx^2+V$ on an interval $I$ containing zero, with real locally integrable $V$. At energy $\lambda$ write $v(\lambda,x)=(c(\lambda,x),s(\lambda,x))^{\mathsf T}$ for the real solutions with initial data $(1,0)$ and $(0,1)$ at zero, in value–derivative order. Use the matrix spectral measure $d\Sigma=R\,d\mu$ for the forward transform $Uf(\lambda)=\int_I v(\lambda,x)f(x)\,dx$ on compactly supported inputs, with $R\ge0$ and $\operatorname{tr}R=1$ almost everywhere for $\mu$.

If $E$ is a simple eigenvalue and $u$ is any nonzero eigenfunction for $E$, put $a=(u(0),u'(0))^{\mathsf T}$. Then

$$
 \Sigma(\{E\})=R(E)\mu(\{E\})=\frac{a a^*}{\int_I |u(x)|^2\,dx}.
$$

In particular the off-diagonal entry in the first row is $u(0)\overline{u'(0)}/\|u\|_2^2$. It is the **matrix mass**, not just the trace-one density $R(E)$, that gives the kernel of the eigenprojection: $v(E,x)^{\mathsf T}\Sigma(\{E\})v(E,y)=u(x)\overline{u(y)}/\|u\|_2^2$. No isolation of $E$ from the rest of the spectrum is assumed.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the realization is self-adjoint in complex $L^2(I,dx)$ with its specified endpoint domain.
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): solutions and their first derivatives have locally absolutely continuous representatives; the Cauchy data are taken on these representatives.
- [Positive operator on a real or complex inner product space](../../../operator-theory/bounded-operators/positive-operator-hilbert.md): the matrix density defines a positive quadratic form on two-component vectors, and the transformed squared norm integrates this form against $\mu$.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): in the two-solution representation, multiplication by $\mathbf1_{\{E\}}$ is the spectral projection $P_E$: the indicator multipliers give a projection-valued measure representing the multiplication operator, so spectral-measure uniqueness identifies it. Its range is the eigenspace since $(\lambda-E)F=0$ holds exactly on vectors supported at the singleton, modulo the matrix-weighted null space. In particular $\mu(\{E\})>0$.
- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): simplicity gives $\langle f,P_E f\rangle=|\langle u,f\rangle|^2/\|u\|_2^2$. By the Cauchy normalization $u(x)=v(E,x)^{\mathsf T}a$. For compactly supported $f$, write $b=Uf(E)$. Then $\langle u,f\rangle=a^*b$, whereas the matrix representation gives $\langle f,P_Ef\rangle=b^*\Sigma(\{E\})b$. No limiting value of a resolvent at a real pole is needed.
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): every $b\in\mathbb C^2$ arises in this test. On a compact subinterval $K$ containing zero in its interior the real solutions $c,s$ are independent by their initial data. Their Gram matrix $B=\int_K vv^{\mathsf T}\,dx$ is positive definite: zero quadratic form would make the continuous linear combination vanish on $K$, hence both its Cauchy data zero. Taking $f=\mathbf1_K v^{\mathsf T}B^{-1}b$ gives $Uf(E)=b$. Equality of the two Hermitian quadratic forms on all of $\mathbb C^2$ now identifies their matrices (test on the coordinate vectors, their sum, and their sum with relative phase $i$). Substitution of $u=v^{\mathsf T}a$ gives the kernel, unchanged on rescaling the eigenfunction.

## Expansion

Attach the interior-pair unitary spectral transform of Teschl, §9.6, Lemma 9.28, (9.97)–(9.101), pp. 245–246, including the matrix-weighted norm and intertwining with multiplication by the spectral variable.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=261), AMS Graduate Studies in Mathematics 157 (2014), §9.6, Problem 9.15, printed p. 249. The matrix mass at an eigenvalue is posed as an exercise in Problem 9.15. The interior-pair normalization, forward transform, matrix inner product and inversion are Lemma 9.28, (9.97)–(9.101), pp. 245–246; the Green rows in these same coordinates are (9.106), p. 247. The ordinary derivative at zero and the unweighted spatial norm here match the displayed exercise.
