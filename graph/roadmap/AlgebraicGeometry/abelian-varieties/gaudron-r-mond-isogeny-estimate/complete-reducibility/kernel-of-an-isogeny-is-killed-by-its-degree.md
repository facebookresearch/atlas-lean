# The kernel of an isogeny is killed by its degree

Let $f \colon A \to B$ be an [isogeny](../is-isogeny.md) of
[abelian varieties](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md)
over a field $k$, and let $n = \deg(f)$ be its degree: the order of its kernel
$\operatorname{Ker}(f)$ as a finite group scheme, equivalently the rank of $f_* \mathcal{O}_A$ as a
locally free $\mathcal{O}_B$-module. Then $\operatorname{Ker}(f) \subset \operatorname{Ker}(n_A)$,
where $n_A \colon A \to A$ is multiplication by $n$, $a \mapsto n a$.

## Expansion

The remaining step is to prove that for every finite commutative group scheme $G$ over a field $k$, multiplication by its order $\dim_k\Gamma(G,\mathcal O_G)$ is the zero morphism, including when $G$ is nonreduced. Milne states the resulting inclusion for isogeny kernels without proof.

## Depends on

- [Abelian Scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md),
  for abelian varieties over $k$
- [Isogeny of abelian schemes](../is-isogeny.md), for isogenies and their degree
- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md), for the finite flat kernel
  of an isogeny (its item 1) and for $n_A$ and its kernel (its item 2)

## Proof depends on

- [The order of an isogeny kernel equals the degree](isogeny-kernel-order-equals-degree.md)

## Sources

- J. S. Milne, "Abelian varieties", revised version of 2 January 2022,
  <https://www.jmilne.org/math/xnotes/AVs.pdf>: §8, the paragraph after the proof of
  Proposition 8.1, p. 12.
