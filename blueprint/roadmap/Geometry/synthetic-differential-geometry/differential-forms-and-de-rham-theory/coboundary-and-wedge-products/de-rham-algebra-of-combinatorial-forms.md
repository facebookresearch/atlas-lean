# The cup product of combinatorial forms is graded-commutative

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds.
Let $M$ be a manifold.

1. If $A$ is a commutative algebra whose underlying vector space is a KL vector space, then for
   $A$-valued simplicial forms $\omega$ of degree $k$ and $\theta$ of degree $l$,
   $\omega\cup\theta=(-1)^{kl}\,\theta\cup\omega$.
2. If $A$ is a KL vector space with a bilinear multiplication $\cdot:A\times A\to A$ and $\omega$ is an
   $A$-valued $1$-form, then $\omega(x,y)\cdot\omega(y,z)=-\,\omega(y,z)\cdot\omega(x,y)$ for every
   infinitesimal $2$-simplex $(x,y,z)$; hence $\omega\wedge\omega=\tfrac12[\omega,\omega]$, where
   $\wedge$ is the cup product for the multiplication of $A$ and $[\omega,\omega]$ the cup product for
   the commutator $(a,b)\mapsto a\cdot b-b\cdot a$.

## Depends on

- [The cup product of simplicial forms is a form](cup-product-of-forms-is-a-form.md)
- [The cup product of combinatorial forms](wedge-of-combinatorial-forms.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.5, Propositions 3.5.3 and 3.5.4. [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
