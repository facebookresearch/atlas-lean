# Unique path integration of a groupoid connection

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

A connection $A$ in an internal groupoid $\Phi\rightrightarrows M$ admits
path integration if, for each $\gamma:R\to M$, there is a unique functor
$I_\gamma:R\times R\to\Phi$ from the codiscrete groupoid over $\gamma$
with $I_\gamma(s,t)=A(\gamma(s),\gamma(t))$ whenever $s\sim t$.
Explicitly $I(s,t):\gamma(s)\to\gamma(t)$, $I(s,s)=\mathrm{id}$, and
$I(s,t)I(t,u)=I(s,u)$. These are unique groupoid-valued integrals, not the
scalar integration axiom.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [The neighbour relations of a manifold](../../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md) — `af_dc92adaa07dd3433fde5ea25`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

None.

## Expansion

Link these exact notion/result providers when present:

- Internal groupoids — `af_95803b3af52e9a205d2fa4f3` (statement provider).
- Connections in a groupoid — `af_c77893550e3c294dac6424cd` (statement provider).

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §5.8, path integration on draft p.197. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
