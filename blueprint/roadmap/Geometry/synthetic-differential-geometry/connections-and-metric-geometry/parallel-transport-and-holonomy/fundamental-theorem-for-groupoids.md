# The fundamental theorem of calculus for groupoids

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

If $(\Phi,A)$ admits path integration and is flat on every infinitesimal
triangle contained in the image of $[a,b]$ with $a\sim b$, then
$$(\operatorname{hol}_A)'=A.$$
Conversely, for a path connection $\sigma$ whose derivative admits path
integration, $\operatorname{hol}_{\sigma'}=\sigma$.
The second proof uses $[\gamma(s),\gamma(t)]=\gamma\circ[s,t]$ for $s\sim t$.
These are recovery identities, not global path independence or total trivialization.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Path connections in an internal groupoid](definitions/path-connection.md) — `af_b9363d7206a73fb9955a2707`
- [Unique path integration of a groupoid connection](definitions/path-integration-property.md) — `af_5fe32198731e3b570ead73f4`
- [Holonomy along a path](holonomy-of-a-connection.md) — `af_1b1ee2d1cff37d5e0f750122`
- [The derivative of a path connection](definitions/derivative-of-path-connection.md) — `af_5eeb4095cfa0b9ab964b2df2`
- [Canonical affine combinations in a manifold](../affine-connections/definitions/canonical-manifold-affine-combination.md) — `af_57ce216238c2399b05e08f57`
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [Affine combinations of mutual neighbours in a manifold](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/affine-combinations-in-a-manifold.md) — `af_1427be11fa7be66736141ba9`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §5.8, Theorems 5.8.9–5.8.10 and their preceding hypotheses. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
