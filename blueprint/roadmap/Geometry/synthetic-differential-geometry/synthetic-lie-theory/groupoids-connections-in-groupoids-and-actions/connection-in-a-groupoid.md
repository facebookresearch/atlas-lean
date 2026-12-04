# Connections in a groupoid

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $M$ be a manifold and $\Phi\rightrightarrows M$ an internal groupoid.
A **connection** assigns $\nabla(x,y):x\to y$ to each neighbouring pair,
as a morphism of reflexive symmetric graphs with identity map on objects:
$$
\nabla(x,x)=\mathrm{id}_x,\qquad
\nabla(y,x)=\nabla(x,y)^{-1}.
$$
Diagrammatic multiplication means first the left arrow, then the right.
Flatness adds $\nabla(x,y)\nabla(y,z)=\nabla(x,z)$ on infinitesimal triangles.
Inverse symmetry is a required law, not a consequence of identity transport
for an arbitrary groupoid.

For two connections $\nabla,\Gamma$ the normalized gauge-valued function
$\omega(x,y)=\Gamma(x,y)\nabla(y,x)\in\Phi(x,x)$ is the unique one with
$\omega(x,y)\nabla(x,y)=\Gamma(x,y)$. Thus differences between connections
are expressed by vertex-group-valued 1-forms. This does not assert that every
normalized function acts on inverse-symmetric connections, or that this is an
affine space over an $R$-module in general.

## Depends on

- [Groupoids over a manifold](groupoid.md)
- [The neighbour relations of a vector space](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/neighbour-relation.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §5.2, Definition 5.2.5 and (5.2.2)–(5.2.3); Proposition 5.2.9 for the translation-space formula.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
