# Compact inverse of the shifted Legendre operator

Let $H=L^2((-1,1),dx;\mathbb C)$ with Lebesgue measure. Take $A$ to be the spectral realization of the finite-energy order-zero Legendre problem: in the normalized Legendre basis it acts diagonally with entries $n(n+1)$ for $n=0,1,\ldots$, on the full domain $D(A)$ where the resulting coefficients are square-summable.

The shift $-I-A:D(A)\to H$ is bijective, where $I$ is the identity on $H$ restricted to $D(A)$. Its inverse $(-I-A)^{-1}$, viewed as a map $H\to H$, is compact: the image of the closed unit ball has compact closure in the norm of $H$.

## Depends on

- [Spectral realization of the order-zero Legendre operator](spectral-realization-of-the-order-zero-legendre-operator.md)
- [Unitary Legendre coordinates](unitary-legendre-coordinates.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Legendre polynomial eigenmodes](finite-energy-legendre-polynomial-basis.md): $\lambda_n=n(n+1)$ for $n=0,1,\ldots$.
- [Bounded multipliers preserve $\ell^2$](../../../integral-and-multiplication/diagonal-operators/mem-p-diagonal.md): for the inverse coefficients $b_n=-1/(1+\lambda_n)$ and the domain test with $\lambda_n b_n$.
- [Diagonal operator on ℓ²](../../../integral-and-multiplication/diagonal-operators/diagonal-clm.md): for the bounded inverse multiplier, not the unbounded eigenvalue sequence.
- [Coordinates of a diagonal operator on ℓ²](../../../integral-and-multiplication/diagonal-operators/diagonal-clm-apply.md): for the bounded diagonal with entries $b_n$.
- [Compact diagonal operators on ℓ²](../../../integral-and-multiplication/diagonal-operators/is-compact-operator-diagonal-clm-iff.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, World Scientific (2001), §10.1, p. 248, inverse convention before Proposition 10.7 and §10.5, Example 10.32, p. 272, compact resolvent following (10.39).
- Pinned Mathlib: [compactness via the closed unit ball](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L191-L196), [reciprocals at infinity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Order/Field.lean#L78-L79), [the cofinite filter on the natural numbers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Filter/Cofinite.lean#L207-L210) and [preservation of compactness under precomposition and postcomposition by continuous linear maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Compact/Basic.lean#L271-L288).
