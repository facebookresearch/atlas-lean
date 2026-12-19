# Compact interior support gives zero Sobolev boundary values

Let $\Omega\subseteq\mathbb R^n$ be open, $1\le p<\infty$, and $u\in W^{1,p}(\Omega)$. Suppose $u$ has a representative whose support is a compact subset of $\Omega$: the closure in $\mathbb R^n$ of the set where this representative is nonzero is compact and lies in $\Omega$. Then $u\in W^{1,p}_0(\Omega)$.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Weak partial derivative on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on

- [Meyers–Serrin theorem (H = W)](../../sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md)
- [Smooth partitions of unity subordinate to a finite open cover](../../../distributions/test-function-partition-of-unity.md)
- [Triangle inequality for the $L^p$ seminorm](../../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)
- [Hölder's inequality with an essentially bounded factor](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md)
- [Weak product rule for a smooth Sobolev cutoff](weak-product-rule-for-a-smooth-sobolev-cutoff.md)

## Expansion


The weak product rule gives the derivative of each smooth approximant after multiplication by a fixed cutoff. What remains is to verify the prerequisites for the localization step in Lemma 1.27: choosing a compactly supported cutoff equal to one near the support of $u$ and using the product rule and the $L^p$ bounds to show that the cutoff approximants converge to $u$ in the Sobolev norm.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.9, Lemma 1.27 and proof, pp. 23–24](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=26) (compact support inside the open set); [§1.1, notation, p. 1](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=4) (support) and [§1.2, Remark 1.9(1), p. 5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=8) (representatives).
- Kinnunen, [§1.9, Definition 1.23, p. 21](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=24) (the zero-boundary space and its norm).
