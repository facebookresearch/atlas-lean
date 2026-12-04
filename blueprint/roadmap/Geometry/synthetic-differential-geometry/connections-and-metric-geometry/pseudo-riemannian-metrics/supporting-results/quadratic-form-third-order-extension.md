# The unique symmetric third-order extension of a quadratic form

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

Every quadratic differential form has a unique symmetric extension
$\bar g:M_{(3)}\to R$. In a chart, for $a=y-x\in D_3(V)$, it is
$$\bar g(x,y)=G(x;a,a)+\tfrac12\,dG(x;a,a,a).$$
Here $dG(x;a,a,a)$ differentiates the basepoint variable of $G$ in direction
$a$ and evaluates its two bilinear slots on $a$. Symmetry determines the
cubic term; fourth-degree terms vanish. This is not an extension to all of
$M\times M$.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Quadratic differential forms](../definitions/quadratic-differential-form.md) — `af_3813c71006994cd35e5b1a0e`
- [The differential of a map](../../../synthetic-calculus-and-integration/differentials-and-the-chain-rule/differential-of-a-map.md) — `af_cca3efdf53470d1071b56d44`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [The coordinate tensor of a quadratic differential form](quadratic-form-coordinate-tensor.md) — `af_5ad3f86049295d48e85e0733`
- [Taylor expansion of maps into Kock–Lawvere vector spaces](../../../synthetic-calculus-and-integration/differentials-and-the-chain-rule/taylor-expansion-in-kl-vector-spaces.md) — `af_dd6c2a86a6bdaff5aa34ce25`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §8.1, Proposition 8.1.2, (8.1.2)–(8.1.3). [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
