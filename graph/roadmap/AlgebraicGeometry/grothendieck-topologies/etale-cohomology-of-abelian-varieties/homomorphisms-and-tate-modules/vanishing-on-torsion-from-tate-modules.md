# A homomorphism whose Tate map is divisible by ℓ^n vanishes on the ℓ^n-torsion

Let $A$ and $B$ be [abelian varieties](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a field $k$, $\ell$ a prime
different from the characteristic of $k$, $n \ge 1$, and $\alpha \colon A \to B$ a
[homomorphism](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md), with
$T_\ell \alpha \colon T_\ell A \to T_\ell B$ the induced map of
[Tate modules](homomorphisms-of-abelian-varieties-and-tate-modules.md). If $T_\ell \alpha$ is
divisible by $\ell^n$ in $\operatorname{Hom}_{\mathbb{Z}_\ell}(T_\ell A, T_\ell B)$, then $\alpha$ is
zero on $A_{\ell^n}(\bar k)$, and hence, $A[\ell^n]$ being an étale subgroup scheme of $A$, $\alpha$
is zero on the group scheme $A[\ell^n]$.

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [Homomorphisms of abelian schemes and commutativity](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md), for
  the group $\operatorname{Hom}(A, B)$
- [Homomorphisms of abelian varieties are determined by their action on Tate modules](homomorphisms-of-abelian-varieties-and-tate-modules.md),
  for $T_\ell A$ and $T_\ell \alpha$

## Proof depends on

- [Isogenies of abelian schemes](../../../abelian-varieties/isogenies-of-abelian-schemes.md), for $A[\ell^n]$ a finite
  étale group scheme whose points over a separably closed field are the points of order dividing $\ell^n$ (its items 2 and 3)

## Remarks

- that $T_\ell \alpha = \ell^n \psi$ forces $\alpha$ to vanish on $A_{\ell^n}(k^{\mathrm{sep}})$:
  every point there is the $n$-th component of some $t \in T_\ell A$, as multiplication by $\ell$
  maps $A_{\ell^{m+1}}(k^{\mathrm{sep}})$ onto $A_{\ell^m}(k^{\mathrm{sep}})$, and the $n$-th
  component of $\ell^n \psi(t)$ is $0$; hence $\alpha$ vanishes on the étale group scheme
  $A[\ell^n]$ ([Isogenies of abelian schemes](../../../abelian-varieties/isogenies-of-abelian-schemes.md), items 2 and 3);

## Sources

- J. S. Milne, *Abelian varieties*, in *Arithmetic Geometry* (Proceedings of the Conference on
  Arithmetic Geometry, Storrs, 1984), Springer, 1986, 103–150, <https://www.jmilne.org/math/articles/1986b.pdf>:
  §12, the proof of Lemma 12.6, p. 124 (both conclusions, over the arbitrary base field of the chapter's conventions).
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the proof of Lemma 10.16, p. 49 (the vanishing on
  $A_{\ell^n}$).
