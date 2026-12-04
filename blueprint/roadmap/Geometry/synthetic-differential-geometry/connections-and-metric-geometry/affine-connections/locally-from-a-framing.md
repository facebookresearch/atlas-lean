# When an affine connection comes from a framing

Work in an arbitrary ringed topos $(\mathcal E,R)$, with $R$ a commutative $\mathbb Q$-algebra
object satisfying the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. A manifold is given locally by
formally open charts in finite-free $R$-modules, using the specified openness and cover notion.
Write $x\sim_k y$ for the $k$th neighbour relation and $M_k(x)$ for its monad; $\sim$ and $M(x)$
mean first order. No particular smooth model is chosen.

Let $M$ be modelled on a finite-free $R$-module $V$. Assume the following
local exactness principle on each open under consideration: every map
$\theta:M_{(1)}\to\mathrm{GL}(V)$ with

$$
\theta(x,x)=1,\qquad \theta(y,x)=\theta(x,y)^{-1},\qquad
\theta(x,y)\theta(y,z)=\theta(x,z)
$$

on infinitesimal 2-simplices can, on an open cover, be written
$\theta(x,y)=g(x)^{-1}g(y)$ for a map $g$ to $\mathrm{GL}(V)$.

An affine connection on $M$ locally comes from a $V$-framing if and only if
it is flat. Torsion freeness is not needed for this equivalence.

If closed $V$-valued 1-forms are also locally exact, then a flat torsion-free
connection is locally integrable: locally there is $f:M\to V$ inducing
bijections of first monads and satisfying
$f(\lambda(x,y,z))=f(y)-f(x)+f(z)$. Both local exactness principles are
additional hypotheses, not consequences of KL alone.

All identities and defining laws are uniform in generalized elements and parameters.

## Depends on

- [Framings give flat connections](connection-from-a-framing.md) — `af_abced73dd739004f4119c24a`
- [Flatness and curvature of an affine connection](curvature-of-an-affine-connection.md) — `af_dfbd0ff620430fd9326bc5ba`
- [Torsion-free connections are symmetric](torsion-free-connection.md) — `af_bfe2d6cc4dbc45d6e755942c`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §3.7, Proposition 3.7.3 and Theorem 3.7.4. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
