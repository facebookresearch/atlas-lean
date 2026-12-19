# Unboundedness of the free Schrödinger propagator on $L^p$ for $1\le p<\infty$, $p\ne 2$

Let $n\ge 1$ and let $T(t)=e^{it\Delta}$ be the free Schrödinger evolution on $L^2(\mathbb R^n;\mathbb C)$, with Lebesgue measure. Fix $t\in\mathbb R\setminus\{0\}$ and $1\le p<\infty$ with $p\ne 2$. There is no bounded linear operator from $L^p(\mathbb R^n;\mathbb C)$ to itself that agrees with $T(t)$ on $L^p(\mathbb R^n;\mathbb C)\cap L^2(\mathbb R^n;\mathbb C)$.

## Depends on

- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](free-schrodinger-propagator-dispersive-decay.md)
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): Lebesgue measure in the standard coordinates on $\mathbb R^n$.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](free-schrodinger-propagator-dispersive-decay.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the adjoint of the unitary evolution on $L^2$ is the reverse-time evolution.
- [The operator norm is submultiplicative](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md): precomposition by a bounded operator is bounded on continuous linear functionals.
- [The integral representation of the dual of $L^p$ for $1<p<\infty$](../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-lp-interior.md)
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md)
- [Quadratic-phase formula for free evolution](../../operator-theory/integral-and-multiplication/free-laplacian/quadratic-phase-formula-for-free-evolution.md)

## Expansion


The fixed-time Fourier factorization supplies the representation of the propagator by quadratic phase factors and a rescaled Fourier transform. Attach the reduction from a same-exponent bound to a uniform comparison of distinct conjugate Lebesgue norms on $\mathbb R^n$, and the dilation argument that rules out that comparison. Hunter, §5.4.3, p. 144.

## Sources

- John K. Hunter, *Notes on Partial Differential Equations*, UC Davis, revised June 18, 2014, §5.4.3, (5.22) and the final paragraph following Theorem 5.29, p. 144; §5.3, Theorem 5.16, p. 138.
- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=211), §7.4, (7.38) and (7.41)–(7.42), pp. 199–200, for the free propagator and its dispersive endpoint estimate. The fixed-time failure of a same-exponent bound for the stated range of $p$ is proved here.
