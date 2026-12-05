# The enveloping groupoid of a principal bundle

Work internally in a topos.

The enveloping groupoid has objects $M+\{*\}$. Its $M$-to-$M$ arrows are
those of the gauge groupoid, $x\to *$ arrows are $P_x$, $*\to x$ arrows
are their inverses, and $*\to *$ arrows are $G$.
Besides gauge composition, its products are

$$
u\,v^{-1}=[u,v],\quad u^{-1}v=\delta(u,v),\quad u\,g=ug,
$$

$$
g\,u^{-1}=(ug^{-1})^{-1},\quad [u,v]\,w=u\delta(v,w).
$$

The remaining products are obtained by inversion. The torsor division laws
supply well-defined groupoid structure; this is constructed data, not a reduction theorem.

## Depends on

- [Principal bundles](../principal-bundle.md)
- [The gauge groupoid of a principal bundle](gauge-groupoid-of-principal-bundle.md)
- [Division in a principal torsor](torsor-division.md)

## Proof depends on

- [The division laws of a principal torsor](../supporting-results/torsor-division-laws.md)

## Expansion

Link these exact notion/result providers:

- Internal groupoids — `af_95803b3af52e9a205d2fa4f3` (statement provider).

## Sources

- A. Kock, “Principal bundles, groupoids, and connections”, *Banach Center Publications* 76 (2007),
  185–200, Theorem 3.2 and multiplication table (7), pp.190–192. [Published
  paper](https://tildeweb.au.dk/au76680/PBGC.pdf).
