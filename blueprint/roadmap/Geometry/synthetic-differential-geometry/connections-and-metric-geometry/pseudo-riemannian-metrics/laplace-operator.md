# The Laplace operator with trace normalization

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

For a Riemannian $n$-manifold, $n\geq1$, assume the D_L(n) KL property.
For a global function $f:M\to R$, use the unique coefficient of its restriction
to each Laplacian monad and define
$$\Delta f(x)=nL_{f|_{M_L(x)}}(x).$$
The uniform local-coefficient theorem constructs this map $R^M\to R^M$.
Equivalently the reflected difference is $\Delta f(x)g(x,z)/n$.
This is the published journal normalization, not the author draft's missing
factor. Coordinate trace formulae are separate results.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Riemannian metrics](definitions/riemannian-metric.md) — `af_f74f085cd0699add2acfa218`
- [The specific KL property for D_L(n)](definitions/d-l-kock-lawvere-property.md) — `af_7a61c05d009c8eabd7a17953`
- [Laplacian (isotropic) neighbours](laplacian-neighbours.md) — `af_06307eb5093e1e5675ced9da`
- [The connection selected by a pseudo-Riemannian metric](definitions/levi-civita-connection.md) — `af_767171b99f0ccd540e893e05`
- [Second-order point reflection](definitions/second-order-reflection.md) — `af_d02ef508c453a1519106dd37`
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [The unique coefficient of every local Laplacian-monad function](supporting-results/local-laplacian-coefficient.md) — `af_4a27941045a95bf970a636b0`

## Sources

- A. Kock, “Infinitesimal aspects of the Laplace operator”, *Theory and Applications of Categories*
  9(1) (2001), 1–16, Theorem 2.4, definition with Delta = nL. [Published
  text](https://www.maths.tcd.ie/EMIS/journals/TAC/volumes/9/n1/n1.pdf).
