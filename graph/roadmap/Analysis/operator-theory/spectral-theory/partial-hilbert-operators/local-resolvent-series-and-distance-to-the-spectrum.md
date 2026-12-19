# A local power series and a spectral-distance bound for the resolvent of a closed operator

Let $A:D(A)\to H$ be a closed, densely defined operator on a separable complex Hilbert space. A point $z$ belongs to $\rho(A)$ when $A-zI:D(A)\to H$ is bijective and its inverse $R(z)$ is bounded on $H$; let $\sigma(A)=\mathbb C\setminus\rho(A)$. If $z_0\in\rho(A)$ and $|z-z_0|\,\|R(z_0)\|<1$, then $z\in\rho(A)$ and

$$ R(z)=\sum_{j=0}^{\infty}(z-z_0)^j R(z_0)^{j+1}. $$

The series converges absolutely in operator norm. Thus $\rho(A)$ is open and $R$ is holomorphic there. For a resolvent point $z_0$ and nonempty spectrum, the size of that disc contained in the resolvent set gives

$$\|R(z_0)\|\;\ge\;\frac{1}{\operatorname{dist}(z_0,\sigma(A))}.$$

The series and disc assertion do not require a spectral point to exist. The inequality is a **lower** bound: normality or self-adjointness is not assumed.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md): the domain, not necessarily the whole space, is part of the operator.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the norm and the series are taken in the space of bounded operators on the Hilbert space.
- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md): when the spectrum is nonempty its distance is the infimum of distances to its points.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the complex differentiability here is for a function with values in the operator-norm space.
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): this is the book's standing restriction on the ambient complex Hilbert space, not a consequence of the operator having dense domain.

## Proof depends on

- [The operator norm is submultiplicative](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md): write $R_0=R(z_0)$ and $h=z-z_0$. Repeated composition gives $\|h^jR_0^{j+1}\|\le \|R_0\|(|h|\|R_0\|)^j$.
- [The geometric series of a real ratio r with |r| < 1 sums to 1/(1 − r)](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geometric-series-convergence.md): the scalar majorant is summable. In the complete normed space of bounded operators on $H$, the partial sums $S_n$ therefore have a norm limit $S$.
- [Weierstrass M-test: normal convergence implies uniform convergence](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md): on any smaller closed disc $|z-z_0|\le r$ with $r\|R_0\|<1$, the summable bounds $\|R_0\|(r\|R_0\|)^j$ apply uniformly to the terms with values in the Banach space of bounded operators on $H$.
- [Closedness of a partial linear map](closed-partial-linear-map.md): for $y\in H$ each $S_ny$ lies in $D(A)$. Using $(A-z_0I)R_0=I$ gives $AS_ny=y+hS_{n-1}y+z_0S_ny$ for $n\ge1$. Closedness of the graph yields $Sy\in D(A)$ and $(A-zI)Sy=y$. For $x\in D(A)$, use $R_0(A-z_0I)x=x$ in the same finite sums to get $S(A-zI)x=x$. Thus the sum is the actual resolvent. Every spectral point must lie outside the open disc so obtained.
- [Analytic On Nhd iff differentiable On of finite Dimensional](../../../complex-analysis/several-complex-variables/holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-iff-differentiable-on-of.md): the convergent local power series makes the resolvent analytic, hence complex differentiable. The finite-dimensional space here is the scalar parameter space $\mathbb C$, not the Hilbert space or the space of operators.

## Related topics

- [Resolvent norm bound for a normal operator](../../eigenvalue-inequalities/bauer-fike-theorem/norm-ring-inverse-sub-smul-one-le.md): the bounded normal-operator estimate goes in the opposite direction and has an additional hypothesis.
- [Ordered first resolvent identity](../../../operator-algebras/banach-algebras-and-functional-calculus/riesz-integral/resolvent-mul-resolvent.md): the algebra identity uses $(zI-A)^{-1}$; here the sign convention is $(A-zI)^{-1}$ and the closed operator may be unbounded.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=97), second edition, AMS Graduate Studies in Mathematics 157, §2.4, (2.84)–(2.89), Theorem 2.16 and (2.91), pp. 85–86. For the convention see (2.69)–(2.71), p. 83. The separable complex Hilbert-space convention is stated on p. 66.
- Pinned Physlib, [openness for partial operators](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/Basic.lean#L682-L696 "LinearPMap.resolventSet_isOpen") and [the first resolvent identity in this sign convention](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Operators/SpectralTheory/Basic.lean#L852-L872 "LinearPMap.resolvent_sub'"). Pinned Mathlib, [geometric summability in a complete normed ring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Normed.lean#L426-L428 "summable_geometric_of_norm_lt_one") and [differentiation of the algebra resolvent with the opposite sign](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Algebra/GelfandFormula.lean#L54-L61 "spectrum.hasDerivAt_resolvent_const_left"). For completeness of the operator space when the Hilbert codomain is complete, see [the continuous-linear-map completeness instance](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/Spaces/ContinuousLinearMap.lean#L175-L183).
