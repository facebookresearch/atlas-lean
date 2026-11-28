# Coalescent point process of a sample from a critical birth–death tree

Let $N,t>0$, $0<p<N$, and let $n\ge1$ be an integer. Start a planar critical birth–death tree, with birth and death rates both $1$, at time $Nt$ before observation. Independently retain each extant individual with probability $p/N$, divide all divergence times by $N$, and condition on having exactly $n$ sampled individuals. Write $P^t_n$ for this fixed-origin sampling law.

In planar order, let $H_k$ be the rescaled divergence depth between sampled leaves $k$ and $k+1$, for $1\le k\le n-1$. The ordered depth vector encodes the sample genealogy; for $n=1$ it is the empty vector.

**Theorem 2.1 (preprint).** Under $P^t_n$, the depths $H_1,\ldots,H_{n-1}$ are mutually independent and identically distributed with density

$$x\longmapsto \frac{p}{(1+px)^2}\,\frac{1+pt}{pt}\,\mathbf 1_{(0,t)}(x).$$

**Remark 2.2 (preprint).** The full joint law of this vector is the joint law of the consecutive divergence depths of a critical birth–death tree with birth and death rates $p$, observed at time $t$, with all extant individuals retained and conditioned on exactly $n$ extant individuals. Equivalently, it is the law of a fully sampled rate-$1$ critical tree at time $pt$, conditioned on $n$ extant individuals, followed by division of depths by $p$.

**Consequences of Theorem 2.1 (cf. Remark 2.3).** The joint law is independent of $N$. For a depth coordinate that exists, the relative-depth law $H_k/t$ has the shape determined by $pt$, as seen from the displayed density.

The sampled genealogy uses `none` for no sampled leaves and `some H` for an ordered depth list, with sample count `H.length + 1`. The source parameters exclude zero rates and zero rescaling factors. Endpoint uniforms and nonstabilizing noise have the totalized values specified by the construction; list defaults are off the conditioning event.

The [infinite-origin law](node-depth-law-with-infinite-time-of-origin.md), [random-origin posterior law](posterior-law-of-critical-branching-origin.md), and coalescence-time moments have separate articles.

## Expansion

Independent sampling produces geometric gaps between consecutive sampled labels in the planar population. The source computes the conditional joint distribution of the consecutive sampled depths and identifies it with the fully sampled rate-$p$ genealogy. This is the fixed-origin result stated here.

## Sources

- G. Achaz, C. Delaporte and A. Lambert, *Sample genealogy and mutational patterns for critical branching populations*, arXiv:1407.7720v1, <https://arxiv.org/abs/1407.7720v1>. The numbering used here is that of this preprint.
- Published article: C. Delaporte, G. Achaz and A. Lambert, *Mutational pattern of a sample from a critical branching population*, *Journal of Mathematical Biology* 73 (2016), 627–664, <https://doi.org/10.1007/s00285-015-0964-2>.
