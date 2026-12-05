# Conical stratification

Let $s\colon X\to P$ be a poset stratification. It is *conical at* $x\in X_p$ if some open neighbourhood of $x$ is the image of a stratification-preserving open embedding $Z\times C(Y)\hookrightarrow X$. Here $Z$ is a topological space and $Y\to P_{>p}$ is a stratified space. On the open cone

$$C(Y)=\{*\}\amalg(Y\times(0,\infty)),$$

use the product topology away from the apex; a neighbourhood of the apex must contain $Y\times(0,\epsilon)$ for some $\epsilon>0$. More precisely, an open set meets the complement of the apex in an open set and satisfies the neighbourhood condition if it contains the apex. The label of $(z,*)$ is $p$, and that of $(z,y,t)$ for $t>0$ is the label of $y$. The stratification is *conical* if it is conical at every point. No conicality or compactness hypothesis on the link $Y$ is part of the definition, and $C(\varnothing)$ consists of its apex.

This open cone convention is not the definition of the [quotient cone on $Y\times[0,1]$](../../../algebraic-topology/homotopy-theory/cones-and-suspensions/let-x-be-a-topological-space-and-give-0.md).

## Depends on

- [Poset-stratified topological space](poset-stratified-space.md)

## Sources

- Peter J. Haine, Mauro Porta and Jean-Baptiste Teyssier, [*Exodromy beyond conicality*](https://doi.org/10.1112/topo.70091), Journal of Topology 19 (2026), Example 2.2.13, specifying conicality in the sense of Lurie's Definition A.5.5.
- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Definitions A.5.3 and A.5.5 and Remarks A.5.4 and A.5.6, for the cone neighbourhoods and the exact chart condition.
