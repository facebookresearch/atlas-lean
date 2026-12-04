# Any symmetric-connection logarithm describes Laplacian neighbours

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

For a pseudo-Riemannian metric and any symmetric affine connection,
$$z\sim_Lx\ \Longleftrightarrow\ z\sim_2x\text{ and }
  \log_x^{(2)}z\in D_L(T_xM,\langle-,-\rangle_x).$$
The logarithm's quadratic correction leaves the bilinear D_L condition
unchanged. The connection need not be compatible with the metric; in
particular the result applies to its Levi-Civita connection.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Laplacian (isotropic) neighbours](../laplacian-neighbours.md) — `af_06307eb5093e1e5675ced9da`
- [Second-order logarithms of symmetric affine connections](../definitions/second-order-logarithm.md) — `af_8eb8af009d8800aacc014ab7`
- [Symmetric affine connections](../../affine-connections/definitions/symmetric-affine-connection.md) — `af_ee390c807eb2a6e39fe64985`
- [The bilinear D_L construction](../definitions/laplacian-infinitesimal-space.md) — `af_efbe1a484c230139ce8f2301`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [Quadratic corrections do not change D_L membership](quadratic-corrections-preserve-d-l.md) — `af_f9297c091ab55e8bedab5162`
- [The tangent pairing is the symmetric bilinear coordinate tensor](quadratic-tangent-pairing-is-bilinear.md) — `af_9d442cc41d06df11047e815a`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §8.3, Proposition 8.3.9 and the degree argument of Proposition 8.3.1.
  [Author draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009
  author draft; numbering to verify against print.
