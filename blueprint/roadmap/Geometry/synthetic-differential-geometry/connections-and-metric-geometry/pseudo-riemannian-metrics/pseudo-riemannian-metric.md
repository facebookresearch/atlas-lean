# Pseudo-Riemannian metrics

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

A pseudo-Riemannian metric is a quadratic differential form whose tangent
pairing is nondegenerate at every point: each adjoint
$$\widehat g_x:T_xM\longrightarrow(T_xM)^*$$
is a linear isomorphism. Its target is the fibre of the supplied cotangent
bundle. The pairing-bilinearity theorem supplies the adjoint's linear type.
Positive definiteness, localness of $R$ and formal reality are not required.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Quadratic differential forms](definitions/quadratic-differential-form.md) — `af_3813c71006994cd35e5b1a0e`
- [The tangent pairing of a quadratic differential form](definitions/quadratic-tangent-pairing.md) — `af_66fc0e70fc46a4b86ca78684`
- [Classical cotangents and the cotangent bundle](../../microlinearity-and-tangent-bundles/cotangent-vectors-and-differentials/cotangent-bundle.md) — `af_b3bb2373b5bb78e72edbdbd7`
- [Nondegeneracy in the dual-isomorphism convention](definitions/dual-isomorphism-nondegeneracy.md) — `af_fcced382bd516ceb2bddccc9`
- [Manifolds](../../synthetic-differential-topology/formally-etale-maps-and-formal-manifolds/manifold-in-kocks-sense.md) — `af_1d738b31d69c078d8a1c655c`
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md) — `af_a7c1fe4389931c37eebc8adb`

## Proof depends on

- [The tangent pairing is the symmetric bilinear coordinate tensor](supporting-results/quadratic-tangent-pairing-is-bilinear.md) — `af_9d442cc41d06df11047e815a`
- [Tangent spaces of an n-dimensional manifold are n-dimensional vector spaces](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-spaces-of-manifolds.md) — `af_d82614c44961c00ceab2a890`

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §8.1, nondegeneracy and (8.1.4), draft pp.253–254. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
