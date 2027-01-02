# Divisibility of a homomorphism of abelian varieties is detected on Tate modules

Let $A$ and $B$ be [abelian varieties](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a field $k$, $\ell$ a prime
different from the characteristic of $k$, $n \ge 1$, and $\alpha \colon A \to B$ a
[homomorphism](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md), with
$T_\ell \alpha \colon T_\ell A \to T_\ell B$ the induced map of
[Tate modules](homomorphisms-of-abelian-varieties-and-tate-modules.md). If $T_\ell \alpha$ is
divisible by $\ell^n$ in $\operatorname{Hom}_{\mathbb{Z}_\ell}(T_\ell A, T_\ell B)$, then $\alpha$ is
divisible by $\ell^n$ in $\operatorname{Hom}(A, B)$: $\alpha = \beta \circ \ell^n_A$ for a
homomorphism $\beta \colon A \to B$.

This is Milne's Lemma I.10.16, and Lemma 12.6 of his 1986 survey.

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [Homomorphisms of abelian schemes and commutativity](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md), for
  the group $\operatorname{Hom}(A, B)$
- [Homomorphisms of abelian varieties are determined by their action on Tate modules](homomorphisms-of-abelian-varieties-and-tate-modules.md),
  for $T_\ell A$ and $T_\ell \alpha$

## Proof depends on

- [A homomorphism whose Tate map is divisible by ℓ^n vanishes on the ℓ^n-torsion](vanishing-on-torsion-from-tate-modules.md),
  for $\alpha$ zero on $A[\ell^n]$
- [A homomorphism vanishing on the ℓ^n-torsion factors through multiplication by ℓ^n](../../../abelian-varieties/rigidity-line-bundles-and-duality/isogenies-over-a-field/factoring-through-multiplication-by-ell-n.md),
  for $\alpha = \beta \circ \ell^n_A$

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Remark 8.12, p. 39; Lemma 10.16 and
  its proof, p. 49.
- J. S. Milne, *Abelian varieties*, in *Arithmetic Geometry* (Proceedings of the Conference on
  Arithmetic Geometry, Storrs, 1984), Springer, 1986, 103–150, <https://www.jmilne.org/math/articles/1986b.pdf>:
  §12, Lemma 12.6 and its proof, p. 124.
