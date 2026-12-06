# Section spaces of a left fibration on exit-path simplices

Let $X\to P$ be a poset-stratified space, $S_X=\operatorname{Sing}_P(X)$, and $M\to S_X$ a left fibration, i.e. a simplicial map lifting against $\Lambda^n_i\hookrightarrow\Delta^n$ for $0\leq i<n$. Given a simplicial set $K\to S_X$, the section simplicial set $\operatorname{Map}_{/S_X}(K,M)$ has $n$-simplices the maps $K\times\Delta^n\to M$ over $S_X$, with the product mapped to $S_X$ through $K$. This section simplicial set is a Kan complex. In particular it applies to $K=\operatorname{Sing}_P(U)$ with its inclusion for any open $U\subseteq X$; no conicality or paracompactness is required here.

## Depends on

- [Exit-path simplicial set](../exit-path-simplicial-set.md)
- [Is Left Fibration](../../../../not-yet-classified/simplicial-covariant-models/is-left-fibration.md)
- [Mapping Over](../../../../not-yet-classified/simplicial-covariant-models/mapping-over.md)
- [Kan complex](../../../kan-complex.md)

## Proof

The map of simplicial exponentials $M^K\to S_X^K$ is a left fibration by the exponentiation lifting result. Take its strict fibre at the vertex $K\to S_X$. This is the specified simplicial set over the base, and a fibre of a left fibration is Kan because a left fibration over a point is a Kan complex. Precomposition in $K$ and postcomposition over $S_X$ in $M$ act by composition on each simplex.

## Sources

- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, §2.1.2 and Corollary 2.1.2.9, for exponentiation and the Kan fibres of left fibrations.
- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Construction A.9.2, for the application to the stratified singular simplicial set of an open.
