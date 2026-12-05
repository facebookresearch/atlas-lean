# The Spivak–Klein spectral local system

Let $S$ be a $U$-small Kan complex, $p:S\to *$, and
$\mathrm{Sp}_U^S=\operatorname{Fun}(S,\mathrm{Sp}_U)$, with $p_!\dashv p^*\dashv p_*$.
The Spivak–Klein local system $D_S:S\to\mathrm{Sp}_U$ has fiber
$$
D_S(s)=\lim_{t\in S}\Sigma^\infty_+\operatorname{Map}_S(s,t).
$$
For the classifying space $S=BG$ of a topological group $G$, set $G_\ell=G\times1$
and $G_r=1\times G$. Then $D_{BG}=(\Sigma^\infty_+G)^{hG_\ell}$, with the
remaining $G_r$-action. The two actions on $G$ are $(g,h)x=gxh^{-1}$.
This is a naive (coherent) $G$-spectrum, not a genuine representation-indexed
spectrum; $BG$ uses the topology of $G$.

## Proof sketch

The kernel is the path-space functor, followed by suspension spectrum in
each fiber and cohomology in its second variable. Its transport along
$u:s\to s'$ is inverse precomposition $\gamma\mapsto\gamma\circ u^{-1}$,
and transport along the other variable is postcomposition. Equivalently, the
family $s\mapsto s_!\mathbb S$ of basepoint-induced spheres is the diagonal
pushforward of the sphere; its value at $(s,t)$ is the suspended path space.
Applying $p_*$ fiberwise gives $D_S$. At the basepoint of $BG$ the two transports
become the right and left regular actions. The limit is over the left action,
so inverse right translation gives the retained action.

## Depends on

- [Spectra parametrized by a space](../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectra.md)
- [Pushforward of a parametrized spectrum](../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectrum-pushforward.md)
- [Suspension spectra](../../suspension-spectra.md)

## Proof depends on

- [Limit in an infinity-category](../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)

## Expansion

Describe the two-variable path kernel and its coherent transport. In the group
presentation, compare the derived limit with the equivariant function spectrum
from $EG_+$ in a stable symmetric-spectrum model, retaining the commuting
right action throughout. This comparison identifies the local systems, not only
their fibers after forgetting actions.

## Sources

- T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409 — [published source](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(iv) and Definition I.4.2, p. 235; fiber and group formulas on p. 236; proof of (iv), p. 237.
- J. R. Klein, *The dualizing spectrum of a topological group*, Mathematische Annalen 319 (2001), 421–456 — [published source](https://doi.org/10.1007/s002080100147), definition on p. 422 and §3, pp. 435–436.
