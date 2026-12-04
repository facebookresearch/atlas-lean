# Infinitesimal integrability of an affine connection

Work in a ringed topos $(\mathcal E,R)$ with a commutative $\mathbb Q$-algebra object $R$ satisfying
the KL axioms for $D_k(V)$ and $\widetilde D(m,n)$. Manifolds use the specified openness and
finite-free chart structures. $M_k(x)$ is the $k$th monad, and $\sim$ means first-order
neighbouring.

An affine connection on $M$ is integrable into a finite-free $V$ if there is
$f:M\to V$ which maps every first monad bijectively onto the first monad at
$f(x)$ and satisfies
$$f(\lambda(x,y,z))=f(y)-f(x)+f(z)\qquad(x\sim y,\ x\sim z).$$
This is the source's infinitesimal étale condition, not a global inverse for $f$.
Local integrability means such data exist after restriction to an open cover.

All laws and assertions are uniform in generalized elements and parameters.

## Depends on

- [Affine connections](../affine-connection.md) — `af_226e5c565de3ff0e330fd0d9`
- [The neighbour relations of a manifold](../../../synthetic-differential-topology/open-inclusions-and-manifolds/neighbour-relations-of-a-manifold.md) — `af_dc92adaa07dd3433fde5ea25`

## Proof depends on

None.

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180, Cambridge
  University Press, 2010, §2.4, Definitions 2.4.4–2.4.5. [Author
  draft](https://tildeweb.au.dk/au76680/SGM-final.pdf). Numbering checked in the August 2009 author
  draft; numbering to verify against print.
