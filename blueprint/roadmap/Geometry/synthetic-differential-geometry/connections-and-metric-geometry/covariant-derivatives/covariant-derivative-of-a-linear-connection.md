# The differential operator of a linear connection

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

Let $E\to M$ be a vector bundle with Euclidean (vector-KL) fibres and a
linear connection $P$. For a tangent vector $\tau$ at $x$ and section $Z$,
define $\nabla_\tau Z\in E_x$ as the unique principal part

$$
P_{x,\tau(d)}(Z(\tau(d)))=Z(x)+d\nabla_\tau Z\qquad(d\in D).
$$

For a vector field $X$, the values $\nabla_{X(x)}Z$ define a section
$\nabla_X Z$. The definition is meaningful also for a section 1-jet around $x$;
it uses only the indicated infinitesimal values, not a global flow.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Bundle connections](../bundle-connections-and-curvature/bundle-connection.md) — `af_de29a0e5116d69ca74ccd2ce`
- [Vector field](../../microlinearity-and-tangent-bundles/vector-fields-and-infinitesimal-transformations/vector-field.md) — `af_02a18d2e3162c33771dafb0d`
- [Tangent bundle M^D](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-bundle.md) — `af_71bc491daaa635f4b9d9f914`
- [Modules satisfying the vector form of the Kock–Lawvere axiom](../../kock-lawvere-axiom/modules-satisfying-the-kock-lawvere-axiom/kock-lawvere-axiom-for-modules.md) — `af_e78a0873e1d61f1aae82b665`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §4.6, the principal-part definition preceding Proposition 4.6.1 and the
  globalization preceding Theorem 4.6.3. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
