# Recovering wave stiffness from three cosine samples

Let $A$ be a nonnegative self-adjoint operator, the stiffness, on a complex Hilbert space $H$. For the wave equation $u''+Au=0$ with zero initial velocity, the displacement at time $h$ is given by $C_h(A)=\cos(h\sqrt A)$ acting on the initial displacement. Suppose that the **operators**, not just the spectra or a few vector measurements, are known. If $s,t>0$ and $s/t$ is irrational, then the three measurements

$$C_s(A),\quad C_t(A),\quad C_{s+t}(A)$$

determine $A$, including its domain if it is unbounded. No choice of just two positive times is injective on all nonnegative scalar stiffnesses.

With $s,t$ as above, on each fixed band the inverse is stable even for operators that do not commute. Precisely, given $0<L<\infty$ there is a finite $K=K(s,t,L)$ independent of $H$ such that, for $0\le A,B\le L I$ and $d=\max_{h\in\{s,t,s+t\}}\|C_h(A)-C_h(B)\|$,

$$\|A-B\|\le Kd,\qquad \|\sqrt A-\sqrt B\|\le (4/\pi)\sqrt{Kd}.$$

The exponent $1/2$ for the frequency operator $\sqrt A$ cannot be improved on a band containing zero, already for scalars. There is no uniform inverse estimate without a band: along a sequence of scalar stiffnesses tending to infinity all three samples converge to those of zero.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Spectral integration against a projection-valued measure](../../../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md)
- [Projection-valued measures on a Hilbert space](../../../../operator-theory/spectral-theory/projection-valued-measures.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/bounded-linear-operator.md)
- [Positive operator on a real or complex inner product space](../../../../operator-theory/bounded-operators/positive-operator-hilbert.md)
- [Positive square roots are unique](../../../../operator-algebras/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md)

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Rectangle uniqueness for measures on $\mathbb{R}^d$](../../../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/eq-of-forall-ioc-eq.md)
- [Inverse function theorem](../../../../calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=160), §5.1, Problem 5.3, (5.8)–(5.10), printed pp. 148–149, for the abstract wave equation and its propagator; the page uses only the cosine term, acting on the initial displacement with zero initial velocity, as the definition of $C_h(A)$. The main result is derived here.
