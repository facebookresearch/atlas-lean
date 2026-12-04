# Connections in a groupoid

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$, and the openness
notion with formally étale open inclusions used for Kock manifolds. Identities
are uniform in generalized elements and parameters.

Let $M$ be a manifold and $\Phi\rightrightarrows M$ an internal groupoid.
A connection assigns $\nabla(x,y):x\to y$ to each neighbouring pair, as a
morphism of reflexive symmetric graphs with identity map on objects:
$$
\nabla(x,x)=\mathrm{id}_x,\qquad\nabla(y,x)=\nabla(x,y)^{-1}.
$$
Diagrammatic multiplication means first the left arrow, then the right.
Flatness adds $\nabla(x,y)\nabla(y,z)=\nabla(x,z)$ on infinitesimal triangles.
Inverse symmetry is a required law, not a consequence of identity-only
transport for an arbitrary groupoid.

For two connections $\nabla,\Gamma$, the normalized gauge-valued function
$\omega(x,y)=\Gamma(x,y)\nabla(y,x)\in\Phi(x,x)$ is the unique one with
$\omega(x,y)\nabla(x,y)=\Gamma(x,y)$. Thus their differences are expressed
by vertex-loop functions. This does not claim that every normalized
function preserves inverse-symmetric connections, or that the connection
space is generally affine over an $R$-module.

## Depends on

- [Groupoids over a manifold](groupoid.md)
- [The neighbour relations of a vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/neighbour-relation.md)
- [The gauge group bundle of an internal groupoid](../../../../CategoryTheory/regular-and-extensive-categories/groupoid-actions-and-bundles/gauge-group-bundle.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §5.2, Definition 5.2.5 and (5.2.2)–(5.2.3); Proposition 5.2.9 for the displayed gauge-difference formula. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
  These locators refer to the August 7, 2009 beta; print numbering remains to verify.
