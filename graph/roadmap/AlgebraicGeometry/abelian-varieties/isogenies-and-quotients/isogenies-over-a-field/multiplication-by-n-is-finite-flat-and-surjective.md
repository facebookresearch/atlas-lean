# Multiplication by n is finite, flat and surjective

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-scheme.md) over a field $k$ and $n \ge 1$
an integer. Then multiplication by $n$, $n_A \colon A \to A$, is finite, flat and surjective: it is
an [isogeny](../../heights-and-isogeny-estimates/gaudron-r-mond-isogeny-estimate/is-isogeny.md).

As $A$ is commutative, $n_A$ is a [homomorphism](../../homomorphisms-of-abelian-schemes.md). Its kernel
is [finite](kernel-of-multiplication-by-n-is-finite.md), and its source and target have the same
dimension, so it is finite, flat and surjective by the
[characterizations of isogenies](characterizations-of-isogenies.md) (condition 3 implies condition 4).

With the [étaleness of multiplication by n](../flatness-and-etaleness-criteria-steps/etale-homomorphisms-of-smooth-groups.md), this gives, over a
separably closed field $K$ in which $n$ is invertible, the hypotheses under which $n_{A_K}$ is a
Galois covering with group $A_n(K)$ acting by translations
([Multiplication by n as a Galois covering](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/multiplication-by-n-as-a-galois-covering.md),
item 1).

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Isogeny of abelian schemes](../../heights-and-isogeny-estimates/gaudron-r-mond-isogeny-estimate/is-isogeny.md), for isogenies

## Proof depends on

- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md), for
  the commutativity of $A$, which makes $n_A$ a homomorphism
- [The kernel of multiplication by n is finite](kernel-of-multiplication-by-n-is-finite.md)
- [Characterizations of isogenies of abelian varieties](characterizations-of-isogenies.md)

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Theorem 7.2 and its proof, p. 33, with
  Proposition 7.1, p. 32.
