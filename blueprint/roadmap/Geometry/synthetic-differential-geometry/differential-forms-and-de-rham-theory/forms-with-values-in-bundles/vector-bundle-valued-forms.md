# Differential forms with values in a vector bundle

Let $\mathcal E$ be a topos and $R$ a commutative ring object containing $\mathbb Q$ and satisfying the
KL axioms for $D_k(V)$ and $\tilde D(m,n)$, with an openness notion as in the definition of manifolds. Let $M$ be a manifold and $E\to M$ a vector bundle whose fibres $E_x$ are KL
vector spaces. A **simplicial differential $k$-form on $M$ with values in $E\to M$** is a law $\omega$
that assigns to each infinitesimal $k$-simplex $(x_0,x_1,\dots,x_k)$ in $M$ an element
$\omega(x_0,x_1,\dots,x_k)\in E_{x_0}$, with $\omega(x_0,\dots,x_k)=0$ if $x_i=x_0$ for some
$i=1,\dots,k$; the object of these forms is written $\Omega^k(E\to M)$. For a product bundle
$M\times W\to M$ with $W$ a KL vector space, such a form is $\omega(x_0,\dots,x_k)=(x_0,\omega'(x_0,\dots,x_k))$
for a simplicial $W$-valued $k$-form $\omega'$ on $M$, so bundle-valued forms generalize forms with
values in a KL vector space.

## Depends on

- [The infinitesimal simplicial and cubical complexes of a manifold](../combinatorial-differential-forms/infinitesimal-simplices.md)
- [Simplicial, whisker and cubical differential forms](../combinatorial-differential-forms/simplicial-differential-form.md)
- [Simplicial differential forms are alternating](../combinatorial-differential-forms/simplicial-forms-are-alternating.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §3.8, the definition of bundle-valued simplicial forms, $\Omega^k(E\to M)$ and the
  product-bundle case (using Proposition 3.1.6). [Author's copy](https://users-math.au.dk/kock/SGM-final.pdf).
