# The gauge groupoid of a principal bundle

Work internally in a topos, so the effective quotients and coproducts exist.

In a topos, the gauge groupoid of $P\to M$ has objects $M$ and arrows
$P\times P$ modulo the diagonal right $G$-action. A class $[u,v]$ is an
arrow $p(u)\to p(v)$. Its identity is $[u,u]$ and inverse $[v,u]$.
If $p(v)=p(v')$ and $g=\delta(v,v')$, diagrammatic composition is

$$
[u,v]\,[v',w]=[ug,w].
$$

Its backward action is $[u,v](a)=u\delta(v,a)$ for $a$ in the fibre at $p(v)$.
The quotient, target types and representative independence use the torsor
structure and division identities, not an assumed global trivialization.

## Depends on

- [Principal bundles](../principal-bundle.md)
- [Division in a principal torsor](torsor-division.md)

## Proof depends on

- [The division laws of a principal torsor](../supporting-results/torsor-division-laws.md)

## Expansion

Link these exact notion/result providers:

- Internal groupoids — `af_95803b3af52e9a205d2fa4f3` (statement provider).

## Sources

- A. Kock, “Principal bundles, groupoids, and connections”, *Banach Center Publications* 76 (2007),
  185–200, §2, pp.189–190, PP^(-1) and its action. [Published
  paper](https://tildeweb.au.dk/au76680/PBGC.pdf).
- A. Kock, “Combinatorial notions relating to principal fibre bundles”, *Journal of Pure and Applied
  Algebra* 39 (1986), 141–151, §1, equations (1.3)–(1.6), p.143. [Published
  paper](https://tildeweb.au.dk/au76680/CNRPFB.pdf).
