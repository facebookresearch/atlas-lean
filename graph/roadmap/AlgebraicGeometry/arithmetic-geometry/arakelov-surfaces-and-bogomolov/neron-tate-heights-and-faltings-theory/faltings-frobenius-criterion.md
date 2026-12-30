# Faltings's isogeny criterion via Frobenius polynomials

Let $A$ and $B$ be abelian varieties over a number field $K$, fix an algebraic closure $\bar K$,
and let $\ell$ be a prime. Write $G_K = \operatorname{Gal}(\bar K/K)$. For a finite place
$v \nmid \ell$ of $K$ at which both varieties have good reduction, let $\mathrm{Frob}_v$ be a
lift in the decomposition group at a place of $\bar K$ above $v$ of arithmetic Frobenius
$x \mapsto x^{q_v}$, where $q_v$ is the size of the residue field at $v$. For $C=A,B$ put

$$P_{C,v}(X) = \det\bigl(X I - \mathrm{Frob}_v \mid V_\ell C\bigr) \in \mathbb Q_\ell[X],$$

using the [rational Tate representation](tate-representations-of-abelian-varieties.md) of $G_K$.
Then there exists an isogeny $A \to B$ defined over $K$ if and only if
$P_{A,v}=P_{B,v}$ for all but finitely many such $v$.

## Depends on

- [Abelian schemes](../../../abelian-varieties/abelian-schemes/abelian-scheme.md), for isogenies over $K$
- [Tate representations of abelian varieties over number fields](tate-representations-of-abelian-varieties.md)
- [Néron model of an abelian variety](../../../abelian-varieties/neron-model.md), for good reduction
- [Arithmetic Frobenius conjugacy class](../../../../RingTheory/ramification/frobenius-elements/conjugacy-class-of-the-arithmetic-frobenius-at-a/arith-frob-conj-class.md), in finite unramified quotients at $v$

## Proof depends on

- [Faltings's isogeny criterion via rational Tate modules](faltings-isogeny-criterion.md)
- [Faltings's semisimplicity theorem](faltings-semisimplicity.md), for both representations
- [Néron model over the ring of integers](../../../abelian-varieties/stable-faltings-height/neron-model-over-a-ring-of-integers.md), item 3, for good reduction away from a finite set
- [Unramified ℓ-power torsion at places of good reduction](../../../abelian-varieties/good-reduction-l-power-torsion-unramified.md), for independence of the Frobenius lift
- [Chebotarev density theorem](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/chebotarev-density-theorem.md), for finite Galois extensions of $K$
- [Brauer–Nesbitt theorem](../../../../NumberTheory/algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/proof-of-realizability-over-a-finite-subfield/semisimple-representations-with-equal-characteristic-polynomials-are-isomorphic.md), for semisimple representations of $G_K$

## Expansion

State separately the independence of the characteristic polynomial from the Frobenius lift,
conjugacy under a change of place above $v$, and the density of Frobenius conjugacy classes in
$G_K$ outside a finite exceptional set. Include the comparison of the two characteristic
polynomial conventions $\det(XI-F)$ and $\det(I-XF)$ in a fixed dimension.

## Sources

- [ATLAS, *Faltings's isogeny theorem for abelian varieties*](README.md#sources), item 3, Frobenius criterion.
- Gerd Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Inventiones Mathematicae
  73 (1983), 349–366, Satz 3 and Satz 4 (not read; unverified).
- Gerd Faltings and Gisbert Wüstholz (eds.), *Rational Points*, 3rd ed., Aspects of Mathematics E6,
  Vieweg, 1992, Chapter V (not read; unverified).
