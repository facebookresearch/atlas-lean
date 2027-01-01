# Cutoff correction preserving restriction to a subvariety

Let $X$ be a connected compact complex manifold of dimension $n\ge1$ with a smooth hermitian holomorphic line bundle $L$ of positive curvature $\omega=i\Theta_L$. Let $Y$ be a nonempty proper closed reduced analytic subvariety and $U$ an open neighbourhood of $Y$. Use the volume form $\omega^n/n!$.

There are $C>0$ and $k_0$ depending only on these data such that, for $k\ge k_0$ and every holomorphic section $v$ of $L^k$ on $U$ of finite sup norm, there is a global holomorphic section $u$ of $L^k$ with

$$u|_Y=v|_Y,\qquad \|u\|_{L^2(X)}\le C\sup_U|v|.$$

The estimate uses the norm of the given extension on $U$, not just the norm on $Y$.

## Depends on

- [Hermitian holomorphic line bundles in local frames](hermitian-lines.md)
- [Holomorphic section of a tensor product of line-bundle powers](section.md)
- [Hermitian and Kähler manifolds](../../hodge-theory/kahler-hodge-theory/hermitian-and-kahler-manifolds.md)
- [Kähler identities for bundle-valued forms](../../birational-geometry/l2-extension-and-currents/bundle-valued-kahler-identities.md), for the curvature and the Chern connection.

## Proof depends on

- [Curvature bound for regularized ideal weights](curvature-bound-for-regularized-ideal-weights.md)
- [Smooth separation of disjoint closed sets](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/smooth-partition-of-unity/smooth-separation-of-disjoint-closed-sets.md), applied to nested neighbourhoods of $Y$ with closures in $U$.
- [L² estimate for a positive line bundle](../../birational-geometry/l2-extension-and-currents/positive-line-bundle-l2-estimate.md), with $q=1$ and the constant exhaustion on compact $X$.
- A locally square-integrable distributional solution of $\bar\partial w=0$ has a holomorphic representative. In a local frame, mollify on a smaller polydisc. The [Bergman norm bound on compact subsets](../../../Analysis/complex-analysis/analytic-function-spaces/bergman-kernels-on-complex-domains/compact-evaluation-bound.md), from iterating the [mean value property](../../../Analysis/complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/mean-value-property-on-circles.md), gives locally uniform convergence from $L^2$ convergence of the holomorphic mollifications. Apply the [Weierstrass convergence theorem in several variables](../../../Analysis/complex-analysis/several-complex-variables/locally-uniform-limits-of-holomorphic-functions/differentiable-on-of-tendsto-locally-uni.md).
- [Kodaira embedding theorem](../../hodge-theory/kahler-hodge-theory/kodaira-embedding-theorem.md), for projectivity and ampleness.
- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md), item 2, for GAGA, Serre vanishing, global generation and finiteness.
- [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md): $H^0(X,L^k)$ is a finite-dimensional real normed space, so its closed balls are compact.
- [Gromov's inequality](gromov-inequality.md), for uniform convergence from $L^2$ convergence at fixed $k$.
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md), for the nonnegative weighted squared norms.

## Expansion

Check the weighted limit against the source. Cut off $v$ inside $U$ by $\chi=1$ near $Y$. Solve for $f_\delta$ with $\bar\partial f_\delta=v\bar\partial\chi$ using the regularized weights. The right side is supported away from $Y$. At fixed $k$, extract a convergent subsequence of the holomorphic differences $\chi v-f_\delta$ as $\delta\downarrow0$. Apply Fatou to the weighted squared corrections on all of $X$, including the zero set of $R$, where $R$ is the sum of squared norms of the equations above. Near any $y\in Y$, $R(z)=O(|z-y|^2)$ in coordinates, so a nonzero limiting correction there would make the integral of the lower limit diverge.

## Sources

- Shouwu Zhang, *Positive Line Bundles on Arithmetic Varieties*, for the extension problem. This auxiliary statement uses the squared metric for curvature.
