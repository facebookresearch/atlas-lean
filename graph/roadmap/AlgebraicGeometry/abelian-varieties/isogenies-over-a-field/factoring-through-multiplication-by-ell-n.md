# A homomorphism vanishing on the ℓ^n-torsion factors through multiplication by ℓ^n

Let $A$ and $B$ be [abelian varieties](../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a field $k$, $\ell$ a prime
different from the characteristic of $k$, $n \ge 1$, and $\alpha \colon A \to B$ a
[homomorphism](../homomorphisms-of-abelian-schemes.md) that is zero on the kernel $A[\ell^n]$ of
multiplication by $\ell^n$. Then $\alpha$ factors through $\ell^n_A$: there is a homomorphism
$\beta \colon A \to B$ with $\alpha = \beta \circ \ell^n_A$, so that $\alpha$ is divisible by $\ell^n$ in
$\operatorname{Hom}(A, B)$.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [Homomorphisms of abelian schemes and commutativity](../homomorphisms-of-abelian-schemes.md), for
  homomorphisms and the group $\operatorname{Hom}(A, B)$
- [Multiplication by n is finite, flat and surjective](multiplication-by-n-is-finite-flat-and-surjective.md), for
  $\ell^n_A$ and its kernel

## Proof depends on

- [Isogenies of abelian schemes](../isogenies-of-abelian-schemes.md), for $\ell^n_A$ finite, flat,
  surjective and étale, with kernel $A[\ell^n]$ (its items 2 and 3)

## Remarks

- that a homomorphism vanishing on the kernel $A[\ell^n]$ of the finite flat surjective
  homomorphism $\ell^n_A$ factors through it (Milne, Remark I.8.12, over an algebraically closed
  field, from the universal property of the quotient $A / A[\ell^n]$).

## Sources

- J. S. Milne, *Abelian varieties*, in *Arithmetic Geometry* (Proceedings of the Conference on
  Arithmetic Geometry, Storrs, 1984), Springer, 1986, 103–150, <https://www.jmilne.org/math/articles/1986b.pdf>:
  §12, the proof of Lemma 12.6, p. 124 (the factorization through $\ell^n$ by the exact sequence
  $0 \to A_{\ell^n} \to A \to A \to 0$, over the arbitrary base field of the chapter's conventions).
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Remark 8.12, p. 39 (over an algebraically
  closed field, a separable isogeny whose kernel contains $A_n$ is divisible by $n$, through the universal
  property of quotients).
