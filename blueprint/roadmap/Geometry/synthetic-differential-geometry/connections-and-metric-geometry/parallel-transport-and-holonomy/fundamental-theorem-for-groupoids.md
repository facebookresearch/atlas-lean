# The fundamental theorem of calculus for groupoids

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

For a path connection $\sigma:M^R\to\Phi$ define its derivative by
$\sigma'(x,y)=\sigma([x,y])$ for $x\sim y$, where
$[x,y](t)=(1-t)x+ty$ is the canonical $M$-valued infinitesimal path.
If $(\Phi,A)$ admits path integration and
$A(x,y)A(y,z)=A(x,z)$ for every infinitesimal 2-simplex contained in the
image of some $[a,b]:R\to M$ with $a\sim b$, then

$$
(\operatorname{hol}_A)'=A.
$$

Conversely, if $\sigma$ is a path connection and $\sigma'$ admits path
integration, then $\operatorname{hol}_{\sigma'}=\sigma$.
These two recovery identities are the fundamental theorem for groupoids.
They do not assert global path independence of every flat connection or
existence of a total trivialization on an arbitrary base.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Holonomy along a path](holonomy-of-a-connection.md) — `af_1b1ee2d1cff37d5e0f750122`
- [Maps preserve affine combinations of mutual neighbours](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/affine-combinations-of-neighbours.md) — `af_0001b9d2f9700331fa6cca83`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §5.8, Theorems 5.8.9–5.8.10 and their preceding hypotheses. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
