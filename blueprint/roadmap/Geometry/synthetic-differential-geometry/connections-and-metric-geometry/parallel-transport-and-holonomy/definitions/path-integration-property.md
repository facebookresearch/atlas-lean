# Unique path integration of a groupoid connection

A connection $A$ in an internal groupoid $\Phi\rightrightarrows M$ admits
path integration if, for each $\gamma:R\to M$, there is a unique functor
$I_\gamma:R\times R\to\Phi$ from the codiscrete groupoid over $\gamma$
with $I_\gamma(s,t)=A(\gamma(s),\gamma(t))$ whenever $s\sim t$.
Explicitly $I(s,t):\gamma(s)\to\gamma(t)$, $I(s,s)=\mathrm{id}$, and
$I(s,t)I(t,u)=I(s,u)$. These are unique groupoid-valued integrals, not the
scalar integration axiom.

## Depends on

- [The neighbour relations of a manifold](../../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md)
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Proof depends on

None.

## Expansion

Link these exact notion/result providers:

- Internal groupoids — `af_95803b3af52e9a205d2fa4f3` (statement provider).
- Connections in a groupoid — `af_c77893550e3c294dac6424cd` (statement provider).

## Sources

- A. Kock, “Combinatorial notions relating to principal fibre bundles”, *Journal of Pure and Applied
  Algebra* 39 (1986), 141–151, §3, definition of an integral, p.146, and Theorem 4.1, p.149.
  [Published paper](https://tildeweb.au.dk/au76680/CNRPFB.pdf).
