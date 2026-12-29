# A singular continuous unitary evolution that returns in operator norm

Let $H=L^2((0,1),dx;\mathbb C)$. For $x\in(0,1)$ let $d_j(x)$ be its $j$th binary digit after the point, using the terminating expansion at dyadic rationals. Set $b_j=2^{2^j}$ for $j\ge1$, and let $A$ be multiplication by $a(x)=\sum_{j\ge1} d_j(x)/b_j$. This bounded self-adjoint operator has purely singular continuous spectral type: all its scalar spectral measures are atomless and carried by a common Lebesgue-null set.

Nevertheless, for $U(t)=e^{-itA}$ and $t_n=2\pi b_n$,

$$
\|U(t_n)-I\|\le \frac{2\pi}{b_n-1},\qquad U(t_n/2)\longrightarrow 0\quad\text{in the weak operator topology}.
$$

Thus a single sequence returns *every* vector to its starting point, uniformly on the unit ball. Yet no nonzero vector has a relatively compact forward orbit. In particular every nonzero vector here has a continuous spectral measure whose Fourier transform does not tend to zero at infinity.

## Depends on

- [Fourier transform of a finite complex Borel measure on the line](../../../harmonic-analysis/oscillatory-integrals-and-restriction/fourier-transform-of-a-complex-borel-measure.md)
- [Multiplication operator on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md): the operator $A$.
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md): spectral projections.
- [Scalar spectral measure of a vector](exists-spectral-measure.md): scalar spectral measures.
- [Absolutely continuous, singular continuous and pure point spectral subspaces](../spectrum-of-self-adjoint-operators/spectral-subspaces-of-the-three-measure-types.md): singular continuous spectral type.
- [The unitary exponential of a self-adjoint operator](../partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md): the group $U(t)=e^{-itA}$.
- [Norm bounds and dense-set tests for strong and weak operator convergence](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/strong-and-weak-limits-of-bounded-operators.md): the weak operator topology.

## Proof depends on

- [Spectral theorem for bounded self-adjoint operators, multiplication form](bounded-self-adjoint-spectral-multiplica.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)

## Expansion

A good expansion links:

- A page stating that, for multiplication $A$ by a bounded real Borel function $a$ on $L^2$, $\phi(A)$ is multiplication by $\phi\circ a$ for every bounded Borel $\phi$, so that the scalar spectral measure of $f$ is the image of $|f|^2\,dx$ under $a$.
- A page stating that $a(x)=\sum_{j\ge1}d_j(x)/b_j$ is injective on $(0,1)$ and takes values in a compact Lebesgue-null set.
- A page stating that the Rademacher functions $(-1)^{d_n}$ tend weakly to $0$: $\int_0^1g(x)(-1)^{d_n(x)}\,dx\to0$ for every $g\in L^1(0,1)$.
- A page stating that, if a unitary group satisfies $U(s_k)\to0$ in the weak operator topology along some $s_k\to\infty$, then no nonzero vector has a relatively compact forward orbit.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.64)–(3.69), printed p. 113, and (3.75)–(3.77), p. 115, for scalar spectral measures and their types. The main result is derived here.
