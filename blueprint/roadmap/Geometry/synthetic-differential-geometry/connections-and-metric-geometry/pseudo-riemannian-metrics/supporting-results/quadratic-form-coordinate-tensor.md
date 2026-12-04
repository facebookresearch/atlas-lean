# The coordinate tensor of a quadratic differential form

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

In a chart $M\subseteq V$, every quadratic differential form has a unique
symmetric bilinear coordinate tensor $G(x;-,-)$ such that
$$g(x,y)=G(x;y-x,y-x)\qquad(y\sim_2x).$$
The coefficients vary morphically with $x$ and parameters. This assertion
uses the full second-order Taylor expansion, not only the first-neighbour
Taylor principle.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Quadratic differential forms](../definitions/quadratic-differential-form.md) — `af_3813c71006994cd35e5b1a0e`
- [Infinitesimal spaces of a finite-dimensional vector space](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/infinitesimal-spaces-of-a-vector-space.md) — `af_ad89aaff952577cbb4fc0989`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [Taylor expansion of maps into Kock–Lawvere vector spaces](../../../synthetic-calculus-and-integration/differentials-and-the-chain-rule/taylor-expansion-in-kl-vector-spaces.md) — `af_dd6c2a86a6bdaff5aa34ce25`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §8.1, (8.1.1), proof of Proposition 8.1.2. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
