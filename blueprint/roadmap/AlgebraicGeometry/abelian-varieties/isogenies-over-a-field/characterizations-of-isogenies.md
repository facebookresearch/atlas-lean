# Characterizations of isogenies of abelian varieties

Let $\alpha \colon A \to B$ be a [homomorphism](../homomorphisms-of-abelian-schemes.md) of
[abelian varieties](../abelian-schemes/abelian-scheme.md) over a field $k$, with kernel
$\operatorname{Ker}(\alpha) = \alpha^{-1}(0_B)$. The following are equivalent:

1. $\alpha$ is surjective and $\operatorname{Ker}(\alpha)$ is finite;
2. $\dim A = \dim B$ and $\alpha$ is surjective;
3. $\dim A = \dim B$ and $\operatorname{Ker}(\alpha)$ is finite;
4. $\alpha$ is finite, flat and surjective.

Condition 4 says that $\alpha$ is an [isogeny](../gaudron-r-mond-isogeny-estimate/is-isogeny.md).

Milne's proof: as $A$ is complete, $\alpha(A)$ is a closed subvariety of $B$. For a point $b$ of
$\alpha(A)$, translation by a point over $b$ carries $\operatorname{Ker}(\alpha)$, after an extension
of scalars, isomorphically onto the fibre $\alpha^{-1}(b)$, so all fibres over $\alpha(A)$ have the
same dimension; by the theorem on the dimension of fibres this dimension is $\dim A - \dim \alpha(A)$,
which gives the equivalence of 1, 2 and 3. Condition 4 implies 1. Conversely, under 1 every fibre has
dimension $0$, so $\alpha$ is quasi-finite; it is proper, as $A$ is complete and $B$ is separated, so
it is finite; then $\alpha_* \mathcal{O}_A$ is a coherent $\mathcal{O}_B$-module, and it is locally
free, so $\alpha$ is flat.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the equality $\dim \alpha^{-1}(b) = \dim A - \dim \alpha(A)$ for every point $b$ of $\alpha(A)$,
  from the theorem on the dimension of fibres (Milne cites Theorem 10.9 of his notes on algebraic
  geometry) and the homogeneity of the fibres under translations; the
  [dimension of the kernel of a homomorphism](../gaudron-r-mond-isogeny-estimate/complete-reducibility/dimension-of-the-kernel-of-a-homomorphism.md)
  is the inequality for $b = 0$;
- the closedness of the image of a complete variety (Milne cites Theorem 7.3 (c) of his notes on
  algebraic geometry);
- the local freeness of $\alpha_* \mathcal{O}_A$ for a finite surjective homomorphism of abelian
  varieties (Milne cites 5.15 and Theorem 13.1 of his notes on algebraic geometry).

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Homomorphisms of abelian schemes and commutativity](../homomorphisms-of-abelian-schemes.md), for
  homomorphisms of abelian varieties
- [Isogeny of abelian schemes](../gaudron-r-mond-isogeny-estimate/is-isogeny.md), for isogenies

## Proof depends on

- [Dimension of the kernel of a homomorphism of abelian varieties](../gaudron-r-mond-isogeny-estimate/complete-reducibility/dimension-of-the-kernel-of-a-homomorphism.md),
  for the dimension of the fibre over $0$
- [Finite morphisms are the proper locally quasi-finite morphisms](../../schemes-and-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md),
  for the finiteness of a proper quasi-finite $\alpha$

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, §7, the definition of an isogeny and
  Proposition 7.1 with its proof, p. 32.
