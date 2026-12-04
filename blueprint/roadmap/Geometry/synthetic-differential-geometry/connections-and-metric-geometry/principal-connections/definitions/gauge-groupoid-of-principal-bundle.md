# The gauge groupoid of a principal bundle

Work internally in a topos, so the effective quotients and coproducts exist.

In a topos, the gauge groupoid of $P\to M$ has objects $M$ and arrows
$P\times P$ modulo the diagonal right $G$-action. A class $[u,v]$ is an
arrow $p(u)\to p(v)$. Its identity is $[u,u]$ and inverse $[v,u]$.
If $p(v)=p(v')$ and $g=\delta(v,v')$, diagrammatic composition is
$$[u,v]\,[v',w]=[ug,w].$$
Its backward action is $[u,v](a)=u\delta(v,a)$ for $a$ in the fibre at $p(v)$.
The quotient, target types and representative independence use the torsor
structure and division identities, not an assumed global trivialization.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Principal bundles](../principal-bundle.md) — `af_2ae5a34b4c3e5ae456fc1bd4`
- [Division in a principal torsor](torsor-division.md) — `af_b31724b2206f65ac3430f0de`

## Proof depends on

- [The division laws of a principal torsor](../supporting-results/torsor-division-laws.md) — `af_3b12eddcf2a9beb48489e236`

## Expansion

Link these exact notion/result providers when present:

- Internal groupoids — `af_95803b3af52e9a205d2fa4f3` (statement provider).

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §5.6, the groupoid $PP^{-1}$ and torsor reconstruction. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
