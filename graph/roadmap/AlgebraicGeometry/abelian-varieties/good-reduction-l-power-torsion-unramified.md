# Néron–Ogg–Shafarevich criterion for abelian varieties, easy direction: ℓ-power torsion

Let $K$ be a number field, $A$ an [abelian variety](abelian-schemes/abelian-scheme.md) over $K$ of dimension $g$, and $v$ a
finite place of $K$, with residue field $k(v)$ of characteristic $p$, at which $A$ has
[good reduction](neron-model.md). Let $K_v$ be the completion of $K$ at $v$, $\bar K_v$ an algebraic closure and
$K_v^{\mathrm{un}} \subseteq \bar K_v$ the maximal unramified extension of $K_v$. Let $\ell$ be a prime with $\ell \neq p$.
Then for every $n \ge 1$, every point of $A(\bar K_v)$ of order dividing $\ell^n$ is defined over $K_v^{\mathrm{un}}$:

$$A(K_v^{\mathrm{un}})[\ell^n] = A(\bar K_v)[\ell^n],$$

and this group has $\ell^{2ng}$ elements.

For an elliptic curve over a discrete valuation ring, the
[Néron–Ogg–Shafarevich criterion, easy direction](../elliptic-curves/over-local-fields-and-reduction/good-reduction-torsion-unramified.md) states the
analogue for its points of order $n$, with $n$ nonzero in the residue field.

## Depends on

- [Abelian scheme](abelian-schemes/abelian-scheme.md), for abelian varieties over $K$ and $K_v$
- [Néron model of an abelian variety](neron-model.md), for good reduction
- [Isogenies of abelian schemes](isogenies-and-quotients/isogenies-of-abelian-schemes.md), for the subgroups of points of order dividing $\ell^n$

## Proof depends on

- [Néron model of an abelian variety](neron-model.md), for the special fibre $A_0$, the bijectivity of the reduction map on points of order dividing $\ell^n$ and the invariance of $A_0$ under unramified extensions
- [Isogenies of abelian schemes](isogenies-and-quotients/isogenies-of-abelian-schemes.md), for the $\ell^{2ng}$ points of order dividing $\ell^n$ of the abelian variety $A_0$ over an algebraic closure of $k(v)$ and of $A$ over $\bar K_v$ (its item 3)

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.0 (2008), <https://www.jmilne.org/math/CourseNotes/AV.pdf>:
  Chapter IV, Theorem 3.5 ($v$ a finite prime of $K$ and $\ell$ a prime distinct from the characteristic of $k(v)$) and
  its proof, p. 141, where Milne names the statement for abelian varieties the Néron criterion. The proof uses that,
  for every prime $\ell \neq \mathrm{char}(k(v))$, reduction maps $A(K_v)_{\ell^n}$ bijectively onto $A_0(k)_{\ell^n}$, and that
  the algebraic group $A_0$ stays the same when $K_v$ is replaced by an unramified extension; when $A$ has good reduction
  ($A_0 = B$ there), it concludes that for every $n$ the group $A(K_v^{\mathrm{un}})_{\ell^n} = A_0(k^{\mathrm{al}})_{\ell^n}$ has
  $\ell^{2n \dim A}$ elements, hence $A(K_v^{\mathrm{un}})_{\ell^n} = A(K_v^{\mathrm{al}})_{\ell^n}$; Chapter I, §17,
  pp. 70–71, for the Néron model, its special fibre $A_0$ and good reduction (Remark 17.2 and case (a)).
