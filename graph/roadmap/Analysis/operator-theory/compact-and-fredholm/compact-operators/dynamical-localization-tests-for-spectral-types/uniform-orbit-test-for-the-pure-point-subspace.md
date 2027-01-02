# Uniform orbit test for the pure point subspace

Let $A$ be self-adjoint on a separable complex Hilbert space $H$, $U(t)=e^{-itA}$, and $(K_n)$ a sequence of bounded operators on $H$. Suppose $K_n(A-iI)^{-1}$ is compact for each $n$ and $K_nv\to v$ in norm for every $v\in H$. Then $\psi\in H$ belongs to the closed span of the eigenvectors of $A$ if and only if

$$\lim_{n\to\infty}\sup_{t\ge0}\|(I-K_n)U(t)\psi\|=0.$$

The supremum is over the full forward orbit, not just a bounded time interval. The $K_n$ need not themselves be projections.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The unitary exponential of a self-adjoint operator](../../../spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Projection-valued measures on a Hilbert space](../../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Is Compact Operator iff mem topological Closure finite Rank Submodule](../../finite-rank-closure/is-compact-operator-iff-mem-topological.md)

## Proof depends on

- [Uniform boundedness principle (Banach–Steinhaus theorem)](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/uniform-boundedness-principle/uniform-boundedness-principle.md): strong convergence gives a uniform bound on the norms of the localizers. Thus the error from a truncated eigenvector expansion is uniformly bounded by a fixed multiple of its norm tail.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): on each eigenvector the evolution multiplies by a scalar of modulus one. A fixed finite sum is therefore localized uniformly in time by strong convergence on its finitely many eigenvectors.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): for each fixed $n$, the average of $\|K_nU(t)c\|$ for continuous $c$ is bounded by the square root of its mean square. Thus $\sup_{t\ge0}\|(I-K_n)U(t)c\|\ge\|c\|$. Subtract the uniformly localized pure point part to get the converse.
- [Mean-square decay on the continuous spectral subspace](../../../spectral-theory/spectrum-of-self-adjoint-operators/time-averages-of-heisenberg-operators/continuous-subspace-time-average.md): used for the bounded operators $K_n$ and for $c$ in the continuous subspace, where $P^{\mathrm c}c=c$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=164), 2nd ed., AMS Graduate Studies in Mathematics 157, §5.2, Theorem 5.8, second identity in (5.19), p. 152; uniform eigenvector truncation (5.20) and converse, p. 153. The separability convention is fixed in §1.2, p. 48.
