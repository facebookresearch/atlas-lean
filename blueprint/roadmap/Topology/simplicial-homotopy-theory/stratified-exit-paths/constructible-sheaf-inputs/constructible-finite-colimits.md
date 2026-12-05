# Finite colimits of constructible sheaves

Let $X$ be a paracompact space locally of singular shape, with a conical $P$-stratification. The full subcategory $\operatorname{Cons}_P(X;\mathcal S)$ of constructible sheaves of spaces is closed under finite colimits taken in the ordinary sheaf $\infty$-category $\operatorname{Sh}(X;\mathcal S)$. The poset $P$ need not satisfy the ascending chain condition.

## Depends on

- [Constructible sheaf on a poset-stratified space](stratum-constructible-sheaf.md)
- [Conical stratification](../conical-stratification.md)
- [Locally of singular shape](locally-of-singular-shape.md)

## Proof

Let $F$ be the colimit of the given finite diagram in $\operatorname{Sh}(X;\mathcal S)$. It suffices to prove local constancy of its inverse image around each point of each stratum. For $x\in X_p$ choose an open $F_\sigma$ conical chart $V\simeq Z\times C(Y)$ at $x$. Its $p$-stratum is the vertex section $Z$. The chart is paracompact and locally of singular shape, the latter because it is open in $X$. The vertex section has both properties by the cone-chart result. Sheaf inverse images along $Z\hookrightarrow V\hookrightarrow X$ preserve colimits, so the inverse image of $F$ on $Z$ is a finite colimit of the corresponding locally constant ordinary sheaves. The singular-shape closure result makes it locally constant. The resulting neighbourhoods cover every stratum and prove constructibility by locality. This is a closure result in the specified ambient ordinary sheaf category, not a preservation assertion for the later exodromy comparison functor.

## Proof depends on

- [Open Fσ conical charts](open-fsigma-conical-charts.md)
- [The vertex stratum of a cone chart inherits local singular shape](cone-chart-vertex-shape.md)
- [Limits and colimits of locally constant sheaves in the singular-shape setting](locally-constant-singular-shape-closure.md)

## Sources

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Lemma A.9.14, with the chart and shape inputs A.5.16 and A.5.18. The ascending chain condition appears in the later Lemma A.9.15, not here.
- Peter J. Haine, Mauro Porta and Jean-Baptiste Teyssier, [*Exodromy beyond conicality*](https://doi.org/10.1112/topo.70091), 2026, Recollection 1.3.8 and Example 1.3.9(2), providing the ordinary closure argument on vertex strata without assuming the stratified comparison in Example 2.2.13.
