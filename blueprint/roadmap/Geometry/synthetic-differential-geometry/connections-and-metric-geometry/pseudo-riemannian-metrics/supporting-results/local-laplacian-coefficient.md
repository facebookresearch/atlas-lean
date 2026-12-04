# The unique coefficient of every local Laplacian-monad function

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

Let $(M,g)$ be Riemannian of dimension $n\geq1$ and assume the specific
D_L(n) KL property. Use reflection for the constructed Levi-Civita connection.
For every $x$ and every local function $f:M_L(x)\to R$, there is a unique
scalar $L_f(x)$ satisfying
$$f(z)+f(\rho_xz)-2f(x)=L_f(x)g(x,z)\qquad(z\sim_Lx).$$
No extension of $f$ beyond $M_L(x)$ is required. The reflected expression
vanishes on the first monad by ordinary KL; orthonormal D_L coordinates and
the specific D_L KL property give its unique coefficient. All data are
uniform in the point, local function and parameters.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Riemannian metrics](../definitions/riemannian-metric.md) — `af_f74f085cd0699add2acfa218`
- [The specific KL property for D_L(n)](../definitions/d-l-kock-lawvere-property.md) — `af_7a61c05d009c8eabd7a17953`
- [Laplacian (isotropic) neighbours](../laplacian-neighbours.md) — `af_06307eb5093e1e5675ced9da`
- [The connection selected by a pseudo-Riemannian metric](../definitions/levi-civita-connection.md) — `af_767171b99f0ccd540e893e05`
- [Second-order point reflection](../definitions/second-order-reflection.md) — `af_d02ef508c453a1519106dd37`
- [Manifolds](../../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [Second-order reflection restricts to the Laplacian monad](reflection-preserves-laplacian-monads.md) — `af_1184dfac2e051aec3fc71623`
- [Second-order reflection is an involution extending first-order reflection](second-order-reflection-laws.md) — `af_e2c0a9565bf7e6a09466b028`
- [Orthonormal bases identify D_L(V) with D_L(n)](orthonormal-d-l-normalization.md) — `af_99fdd7951d9fed9ba7230151`
- [Any symmetric-connection logarithm describes Laplacian neighbours](laplacian-neighbours-log-description.md) — `af_9b9f588d47e049e0b7ca9d1c`
- [Second-order logarithms preserve quadratic norms](../geometry-of-symmetric-connections.md) — `af_8bb69a3a37b1b8701eacf708`
- [The D_L KL property cancels universally quantified squared norms](d-l-squared-norm-cancellation.md) — `af_455260e25851247ce3445dc6`

## Sources

- A. Kock, “Infinitesimal aspects of the Laplace operator”, *Theory and Applications of Categories*
  9(1) (2001), 1–16, Theorem 2.4, the local-function coefficient statement. [Published
  text](https://www.maths.tcd.ie/EMIS/journals/TAC/volumes/9/n1/n1.pdf).
