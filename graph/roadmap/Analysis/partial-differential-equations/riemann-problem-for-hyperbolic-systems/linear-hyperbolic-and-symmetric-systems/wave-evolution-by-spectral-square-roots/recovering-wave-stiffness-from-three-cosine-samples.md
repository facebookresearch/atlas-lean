# Recovering wave stiffness from three cosine samples

Let $A$ be a nonnegative self-adjoint operator, the stiffness, on a complex Hilbert space $H$. For the wave equation $u''+Au=0$ with zero initial velocity, the displacement at time $h$ is given by $C_h(A)=\cos(h\sqrt A)$ acting on the initial displacement. Suppose that the **operators**, not just the spectra or a few vector measurements, are known. If $s,t>0$ and $s/t$ is irrational, then the three measurements

$$C_s(A),\quad C_t(A),\quad C_{s+t}(A)$$

determine $A$, including its domain if it is unbounded. No choice of just two positive times is injective on all nonnegative scalar stiffnesses.

With $s,t$ as above, on each fixed band the inverse is stable even for operators that do not commute. Precisely, given $0<L<\infty$ there is a finite $K=K(s,t,L)$ independent of $H$ such that, for $0\le A,B\le L I$ and $d=\max_{h\in\{s,t,s+t\}}\|C_h(A)-C_h(B)\|$,

$$\|A-B\|\le Kd,\qquad \|\sqrt A-\sqrt B\|\le (4/\pi)\sqrt{Kd}.$$

The exponent $1/2$ for the frequency operator $\sqrt A$ cannot be improved on a band containing zero, already for scalars. There is no uniform inverse estimate without a band: along a sequence of scalar stiffnesses tending to infinity all three samples converge to those of zero.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Positive operator on a real or complex inner product space](../../../../operator-theory/bounded-operators/positive-operator-hilbert.md)
- [Positive square roots are unique](../../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md)

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Rectangle uniqueness for measures on $\mathbb{R}^d$](../../../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/eq-of-forall-ioc-eq.md)
- [Inverse function theorem](../../../../calculus-in-normed-spaces/inverse-function-theorem.md)

## Expansion

A good expansion links:

- For $v\in D(A)$, $h\mapsto C_h(A)v$ is the unique solution of $u''+Au=0$ with $u(0)=v$ and $u'(0)=0$.
- Scalar injectivity: for $s/t$ irrational, $\lambda\mapsto(\cos(s\sqrt\lambda),\cos(t\sqrt\lambda),\cos((s+t)\sqrt\lambda))$ is injective on $[0,\infty)$.
- Operators with the same three cosine samples have the same spectral measure, hence are equal with equal domains.
- Two positive times $s,t$ give equal samples for the distinct scalar stiffnesses $\pi^2(1/s+1/t)^2$ and $\pi^2(1/s-1/t)^2$.
- A smooth compactly supported $G$ on $\mathbb R^3$ with $G(\cos(s\sqrt\lambda),\cos(t\sqrt\lambda),\cos((s+t)\sqrt\lambda))=\lambda$ for $0\le\lambda\le L$.
- Absolute summability of $\sum_k|k|\,|a_k|$ for the Fourier coefficients $a_k$ of a smooth periodic function on $\mathbb R^3$.
- The estimate $\|e^{iaX}-e^{iaY}\|\le|a|\,\|X-Y\|$ for bounded self-adjoint $X,Y$ and real $a$.
- The square-root estimate $\|\sqrt A-\sqrt B\|\le\|A-B\|^{1/2}$ for bounded positive operators.
- The scalar examples showing that the exponent $1/2$ is optimal on a band containing zero and that no estimate holds without a band.
- The Stone–Weierstrass theorem for polynomials on a cube and for trigonometric polynomials on a torus.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Rectangle uniqueness for measures on $\mathbb{R}^d$](../../../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/eq-of-forall-ioc-eq.md)
- [Inverse function theorem](../../../../calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=160), §5.1, Problem 5.3, (5.8)–(5.10), printed pp. 148–149, for the abstract wave equation and its propagator; the page uses only the cosine term, acting on the initial displacement with zero initial velocity, as the definition of $C_h(A)$. The main result is derived here.
