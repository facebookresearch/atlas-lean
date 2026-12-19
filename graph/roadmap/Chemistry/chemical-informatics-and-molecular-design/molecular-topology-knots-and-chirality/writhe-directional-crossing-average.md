# Writhe as Directional Average of Signed Crossings

The writhe of a smooth closed space curve, defined by the Gauss double integral, equals the average over all viewing directions of the signed crossing number of the corresponding planar projection.

Let $\mathbf{r} : \mathbb{R}/\mathbb{Z} \to \mathbb{R}^3$ be a smooth embedding with nowhere vanishing derivative, defining an oriented simple closed curve $C$. Its writhe is

$$
\mathrm{Wr}(C) = \frac{1}{4\pi} \int_0^1 \!\! \int_0^1 \frac{\big(\mathbf{r}(s) - \mathbf{r}(t)\big) \cdot \big(\mathbf{r}'(s) \times \mathbf{r}'(t)\big)}{|\mathbf{r}(s) - \mathbf{r}(t)|^3}\, ds\, dt ,
$$

an absolutely convergent integral. For a unit vector $\nu \in S^2$, let $\pi_\nu$ be orthogonal projection onto the plane $\nu^\perp$. Call $\nu$ regular if $\pi_\nu \circ \mathbf{r}$ is an immersion with only finitely many multiple points, all of them transverse double points. For regular $\nu$ the directional writhe $\mathrm{wr}_\nu(C)$ is the sum over the double points of the crossing signs, where the sign is $+1$ when, viewing from the side toward which $\nu$ points (so the over-strand is the one with larger component along $\nu$), the over-strand must be rotated counterclockwise by less than $\pi$ to align with the under-strand, both oriented by $C$, and $-1$ otherwise. This is the sign convention for which half the sum of crossing signs between two disjoint closed curves equals their Gauss linking integral.

**Theorem.** The set of non-regular directions has measure zero in $S^2$, the function $\nu \mapsto \mathrm{wr}_\nu(C)$ on regular directions is measurable and integrable with respect to $dA$, and

$$
\mathrm{Wr}(C) = \frac{1}{4\pi} \int_{S^2} \mathrm{wr}_\nu(C)\, dA(\nu),
$$

where $dA$ is the standard area measure on $S^2$ of total mass $4\pi$.

## Context

This formula explains why writhe measures the coiling of a closed DNA duplex or polymer ring as seen in projection, and it underlies practical estimates of writhe from microscopy images taken from many viewpoints.

## Depends on

None.

## Proof depends on

None.

## Expansion

Consider the Gauss map $g(s,t) = (\mathbf{r}(s) - \mathbf{r}(t)) / |\mathbf{r}(s) - \mathbf{r}(t)|$ on the torus minus the diagonal, which extends continuously to a compactification by the tangent directions. The writhe integrand is $\frac{1}{4\pi} g^* dA$, so by the area formula $\mathrm{Wr}(C) = \frac{1}{4\pi} \int_{S^2} \sum_{(s,t) \in g^{-1}(\nu)} \operatorname{sign} \det Dg\, dA(\nu)$ for almost every $\nu$. The preimages of $\nu$ are exactly the ordered pairs of parameters whose points project to a double point along $\nu$ with $\mathbf{r}(s)$ above $\mathbf{r}(t)$, and the local degree equals the crossing sign; together with the antipodal direction this counts each crossing of the $\nu$-projection exactly once after averaging, since $\mathrm{wr}_{-\nu} = \mathrm{wr}_\nu$. Sard's theorem gives the measure-zero exceptional set. Prerequisites are the area (coarea) formula for the Gauss map, Sard's theorem, the local degree computation at a crossing, and integrability of the crossing count on $S^2$ for smooth embeddings.

## Sources

- [F. B. Fuller, The writhing number of a space curve, Proceedings of the National Academy of Sciences USA 68 (1971) 815-819](https://doi.org/10.1073/pnas.68.4.815)
- [T. Banchoff, J. H. White, The behavior of the total twist and self-linking number of a closed space curve under inversions, Mathematica Scandinavica 36 (1975) 254-262](https://doi.org/10.7146/math.scand.a-11574)
