# The enveloping groupoid of a principal bundle

Work internally in a topos.

The enveloping groupoid has objects $M+\{*\}$. Its $M$-to-$M$ arrows are
those of the gauge groupoid, $x\to *$ arrows are $P_x$, $*\to x$ arrows
are their inverses, and $*\to *$ arrows are $G$.
Besides gauge composition, its products are
$$u\,v^{-1}=[u,v],\quad u^{-1}v=\delta(u,v),\quad u\,g=ug,$$
$$g\,u^{-1}=(ug^{-1})^{-1},\quad [u,v]\,w=u\delta(v,w).$$
The remaining products are obtained by inversion. The torsor division laws
supply well-defined groupoid structure; this is constructed data, not a reduction theorem.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Principal bundles](../principal-bundle.md) — `af_2ae5a34b4c3e5ae456fc1bd4`
- [The gauge groupoid of a principal bundle](gauge-groupoid-of-principal-bundle.md) — `af_e4b99fd977aaa01acd85106f`
- [Division in a principal torsor](torsor-division.md) — `af_b31724b2206f65ac3430f0de`

## Proof depends on

- [The division laws of a principal torsor](../supporting-results/torsor-division-laws.md) — `af_3b12eddcf2a9beb48489e236`

## Expansion

Link these exact notion/result providers when present:

- Internal groupoids — `af_95803b3af52e9a205d2fa4f3` (statement provider).

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §5.6, Remark 5.6.2. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
