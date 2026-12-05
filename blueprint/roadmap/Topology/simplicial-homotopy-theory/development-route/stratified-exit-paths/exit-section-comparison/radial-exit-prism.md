# The exit-path radial prism

Let $V_g\subseteq Z\times C(Y)$ be a radial neighbourhood with continuous positive radius bound $g$, and give it the conical stratification with vertex label $p$ and $P_{>p}$-stratified link $Y$. Put $K=\operatorname{Sing}_P(V_g)$ and $L=\operatorname{Sing}(Z)$ with vertex inclusion $i:L\hookrightarrow K$. Projection to $Z$ defines a retraction $r:K\to L$. There is a simplicial map $H:K\times\Delta^1\to K$ from $ir$ at $0$ to the identity at $1$, constant in the interval direction on $L$. This is a map of simplicial sets, not a homotopy over $N(P)$ with its base held fixed.

## Depends on

- [Exit-path simplicial set](../exit-path-simplicial-set.md)
- [Radial neighbourhoods of a cone vertex section](../constructible-sheaf-inputs/radial-cone-neighbourhoods.md)

## Proof

On an $n$-simplex $(\sigma,\alpha)$, where $\alpha:[n]\to[1]$, set $s(t)=\sum_{\alpha(j)=1}t_j$ in barycentric coordinates $t$. Keep the $Z$-coordinate of $\sigma(t)$ and multiply its radius by $s(t)$, landing on the apex when the product vanishes. The value stays in $V_g$; continuity at zero uses the uniform-apex topology. The coefficient $s(t)$ is preserved under the affine maps for faces and degeneracies, giving a simplicial map.

Write $j$ for the largest supported vertex of $t$. When $\alpha(j)=0$, all supported vertices lie at $0$, and the new label is $p$. When $\alpha(j)=1$, the scale is positive and the label of $\sigma(t)$ is unchanged. Hence the new chain is obtained by assigning $p$ at the initial vertices with $\alpha(j)=0$ and taking the original labels at the rest. It is still increasing. This verifies the exit-simplex condition and the three indicated restrictions of $H$ directly.

## Sources

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Definition A.6.2 and proof of Lemma A.9.9, for the radial homotopy underlying the prism.
- Peter J. Haine, [*On the homotopy theory of stratified spaces*](https://doi.org/10.24033/asens.2576), Ann. Sci. ENS 57 (2024), 351–384, Recollection 1.2.6, for the last-supported-vertex convention from which the prism formula follows.
- Peter J. Haine, [*On the homotopy theory of stratified spaces*](https://doi.org/10.24033/asens.2576), Ann. Sci. ENS 57 (2024), 351–384, §§1.2.6–1.2.9, for the relative product/realization and parameter operators used by the displayed barycentric construction. The calculation is on the literal simplicial set, not on a replacement.
