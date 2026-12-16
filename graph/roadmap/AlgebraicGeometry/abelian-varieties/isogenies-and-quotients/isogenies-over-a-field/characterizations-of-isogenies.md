# Characterizations of isogenies of abelian varieties

Let $\alpha \colon A \to B$ be a [homomorphism](../../homomorphisms-of-abelian-schemes.md) of
[abelian varieties](../../abelian-schemes/abelian-scheme.md) over a field $k$, with kernel
$\operatorname{Ker}(\alpha) = \alpha^{-1}(0_B)$. The following are equivalent:

1. $\alpha$ is surjective and $\operatorname{Ker}(\alpha)$ is finite;
2. $\dim A = \dim B$ and $\alpha$ is surjective;
3. $\dim A = \dim B$ and $\operatorname{Ker}(\alpha)$ is finite;
4. $\alpha$ is finite, flat and surjective.

Condition 4 says that $\alpha$ is an [isogeny](../../heights-and-isogeny-estimates/gaudron-r-mond-isogeny-estimate/is-isogeny.md).

Milne's proof: by the
[equidimensionality of the fibres](characterizations-of-isogenies-proof/equidimensional-fibres-of-a-homomorphism.md),
$\dim \alpha^{-1}(b) = \dim A - \dim \alpha(A)$ for every point $b$ of $\alpha(A)$, the kernel
included; as $\alpha(A)$ is a
[closed subvariety](characterizations-of-isogenies-proof/homomorphism-is-proper-with-closed-image.md)
of $B$, $\alpha$ is surjective exactly when $\dim \alpha(A) = \dim B$, which gives the equivalence of
1, 2 and 3. Condition 4 implies 1. Conversely, under 1 every fibre has dimension $0$, so $\alpha$ is
quasi-finite; it is proper, so it is finite. Then $\alpha_* \mathcal{O}_A$ is a
[coherent](characterizations-of-isogenies-proof/direct-image-of-a-coherent-sheaf-under-a-proper-map.md)
$\mathcal{O}_B$-module, and it is
[locally free](characterizations-of-isogenies-proof/coherent-sheaf-with-constant-fibre-dimension-is-locally-free.md),
so $\alpha$ is flat. The local freeness needs the fibre $(\alpha_* \mathcal{O}_A)(b)$ to have the same
dimension at every point $b$ of $B$, the one step still to be broken down (see below).

## Expansion

This node is still to be broken down at one step. A good expansion states and links:

- for the finite map $\alpha$, the fibre $(\alpha_* \mathcal{O}_A)(b)$ is the ring
  $\Gamma(\alpha^{-1}(b), \mathcal{O})$ of regular functions on the fibre $\alpha^{-1}(b)$, so that,
  these fibres being
  [translates of the kernel](characterizations-of-isogenies-proof/fibres-are-translates-of-the-kernel.md)
  after an extension of scalars, its dimension over $k(b)$ is the same at every point $b$ of $B$.
  Milne's proof uses this step without a citation. No source cited here states this step.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md), for
  homomorphisms of abelian varieties
- [Isogeny of abelian schemes](../../heights-and-isogeny-estimates/gaudron-r-mond-isogeny-estimate/is-isogeny.md), for isogenies

## Proof depends on

- [Equidimensional fibres of a homomorphism of abelian varieties](characterizations-of-isogenies-proof/equidimensional-fibres-of-a-homomorphism.md),
  for $\dim \alpha^{-1}(b) = \dim A - \dim \alpha(A)$ on $\alpha(A)$
- [A homomorphism of abelian varieties is proper with closed image](characterizations-of-isogenies-proof/homomorphism-is-proper-with-closed-image.md),
  for the closed image and the properness of $\alpha$
- [Finite morphisms are the proper locally quasi-finite morphisms](../../../schemes-and-morphisms/proper-and-projective-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md),
  for the finiteness of a proper quasi-finite $\alpha$
- [Direct image of a coherent sheaf under a proper map is coherent](characterizations-of-isogenies-proof/direct-image-of-a-coherent-sheaf-under-a-proper-map.md),
  for the coherence of $\alpha_* \mathcal{O}_A$
- [A coherent sheaf with constant fibre dimension is locally free](characterizations-of-isogenies-proof/coherent-sheaf-with-constant-fibre-dimension-is-locally-free.md),
  for the local freeness of $\alpha_* \mathcal{O}_A$
- [Fibres of a homomorphism of abelian varieties over its image are translates of the kernel](characterizations-of-isogenies-proof/fibres-are-translates-of-the-kernel.md),
  for the constant dimension of the fibres of $\alpha_* \mathcal{O}_A$

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, §7, the definition of an isogeny and
  Proposition 7.1 with its proof, p. 32.
