# Koszul's law

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

For a linear bundle connection with Euclidean fibres, a vector field $X$,
a section $Z$, and a scalar function $f:M\to R$, the differential operator obeys

$$
\nabla_X(fZ)=X(f)Z+f\nabla_X Z.
$$

Here $X(f)(x)$ is the unique scalar with
$f(X(x,d))=f(x)+dX(f)(x)$. The identity holds as an equality of sections.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [The differential operator of a linear connection](covariant-derivative-of-a-linear-connection.md) — `af_888b68118ca420306861ed38`
- [Directional derivative along a vector field](../../microlinearity-and-tangent-bundles/directional-derivatives/directional-derivative.md) — `af_7fe47b9d1a25e70a11f54e0a`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §4.6, Proposition 4.6.1 and Theorem 4.6.3. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
