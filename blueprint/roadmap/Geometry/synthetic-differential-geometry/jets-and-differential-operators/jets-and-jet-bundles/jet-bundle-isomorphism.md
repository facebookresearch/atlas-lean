# The jet bundle of the product bundle

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

For a manifold $M$ and an object $N$, the product bundle has the canonical
jet-bundle isomorphism

$$
J^k(M\times N\to M)\cong J^k(M,N)
$$

over $M$. It sends the section jet $s(y)=(y,j(y))$ to $j$; its inverse
sends $j:M_k(x)\to N$ to $y\mapsto(y,j(y))$.
The maps respect the source projection, target evaluation and restriction.
No holonomicity of arbitrary sections of either bundle is asserted.

## Depends on

- [The jet bundle J^k E](jet-bundle-of-a-bundle.md)
- [k-jets](k-jet.md)

## Proof depends on

## Sources

- Saunders Mac Lane and Ieke Moerdijk, *Sheaves in Geometry and Logic*,
  Springer (1992), §IV.1, generalized elements, and §IV.7, slice exponentials.
  [Source](https://doi.org/10.1007/978-1-4612-0927-0).

- Anders Kock, *Formal manifolds and synthetic theory of jet bundles*,
  Cahiers de Topologie et Géométrie Différentielle 21(3) (1980), 227–246, §2, the definition of section jets.
  [Published article](https://tildeweb.au.dk/au76680/FMSTJB.pdf).

- Exercise pointer only: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf), Exercise 2.7.8.
  The inverse pairing/projection construction above is the argument.
