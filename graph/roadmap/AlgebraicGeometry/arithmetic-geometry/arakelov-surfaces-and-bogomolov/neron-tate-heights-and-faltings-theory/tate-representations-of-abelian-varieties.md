# Tate representations of abelian varieties over number fields

Let $A$ be an abelian variety over a number field $K$, let $\bar K$ be an algebraic closure and
let $\ell$ be a prime. Write $G_K = \operatorname{Gal}(\bar K/K)$, with its Krull topology.
The integral Tate representation of $A$ is the action of $G_K$ on the $\mathbb Z_\ell$-module

$$T_\ell A = \varprojlim_{n \ge 1} A(\bar K)[\ell^n], \qquad
  \sigma (P_n)_n = (\sigma P_n)_n.$$

Here $P_n$ is killed by $\ell^n$, the transition maps are multiplication by $\ell$, and
$\sigma \in G_K$ acts on the coordinates of each point. The rational Tate representation is the
induced action on

$$V_\ell A = T_\ell A \otimes_{\mathbb Z_\ell} \mathbb Q_\ell, \qquad
  \sigma(t \otimes c) = \sigma(t) \otimes c.$$

We use the $\ell$-adic topologies and the action on points, not the dual action on cohomology.

## Depends on

- [Abelian schemes](../../../abelian-varieties/abelian-schemes/abelian-scheme.md), over $K$
- [Galois action on torsion points](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/galois-torsion-equiv.md)
- [Tate modules of abelian groups](../../../../NumberTheory/algebraic-number-theory/galois-representations/tate-modules/tate-module.md), applied to $A(\bar K)$
- [Induced linear maps on Tate modules](../../../../Algebra/not-yet-classified/tate-module/map-linear-map.md)
- [Rational Tate modules](../../../../NumberTheory/algebraic-number-theory/galois-representations/tate-modules/rational-tate-module.md)

## Proof depends on

This is a definition.

## Sources

- [ATLAS, *Faltings's isogeny theorem for abelian varieties*](README.md#sources), notation before item 1.
- Gerd Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Inventiones Mathematicae
  73 (1983), 349–366, Satz 3 and Satz 4 (not read; unverified).
- Gerd Faltings and Gisbert Wüstholz (eds.), *Rational Points*, 3rd ed., Aspects of Mathematics E6,
  Vieweg, 1992, Chapter V (not read; unverified).
