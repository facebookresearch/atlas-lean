# Formal-manifold monads are locally infinitesimal coordinate spaces

Let $\mathcal E$, $k$, $R$, $M$, $r$ and an atlas $\phi_i:U_i\to M$ satisfy
the hypotheses of the canonical-neighbour theorem: $\mathcal E$ is an
elementary topos, $R$ satisfies Axiom $1''$, the atlas is universally jointly
epic, and its $r$-relation images have a pullback-stable join. Let $M$ have
dimension $n$, and let $C^M_r$ be that canonical relation.

For a parameter object $T$ and $x:T\to M$, put $T_i=T\times_MU_i$. Given
model embeddings $c_i:U_i\rightarrowtail R^n$, there are isomorphisms over
$T_i$

$$
T_i\times_T\mathfrak M_r(x)\cong T_i\times D_r(n).
$$

The family $\{T_i\to T\}$ is jointly epic. In chart $i$ the isomorphism
sends a pair $(u,y)$ with $\phi_i(u)=x(t)$ to
$c_i(v)-c_i(u)$, where $v$ is the unique point in $U_i$ with
$u\sim_r v$ and $\phi_i(v)=y$. Thus, internally, each $r$-monad is
isomorphic to $D_r(n)$; no single global trivialization is asserted.
Use $D_r(0)=1$ for $n=0$.

## Depends on

- [Formal manifolds](formal-manifold.md)
- [Canonical neighbour relations on formal manifolds](canonical-neighbours-on-formal-manifolds.md)
- [Monads of a specified neighbour relation](neighbour-monad.md)
- [Coordinate neighbour relations](coordinate-neighbour-relation.md)

## Proof depends on

- [Canonical neighbour relations on formal manifolds](canonical-neighbours-on-formal-manifolds.md)
- [Model embeddings create the coordinate neighbour relation](model-embeddings-create-neighbours.md)
- [Formally étale model subobjects create the neighbour relation](formally-etale-subobjects-create-neighbours.md)

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, the monad description following
  Proposition I.17.4 and the assertion $M_r(x)\cong D_r(n)$ immediately
  before Proposition 17.5, together with Lemma 17.2's chart comparison.
  The displayed chartwise isomorphisms spell out the internal/local meaning
  of that assertion.
  [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
