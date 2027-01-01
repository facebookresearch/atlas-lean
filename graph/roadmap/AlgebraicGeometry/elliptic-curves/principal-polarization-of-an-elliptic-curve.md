# The principal polarization of an elliptic curve

This node is still to be broken down. It covers the identification of an elliptic curve with its dual abelian
variety through the divisor of its origin, which lets the results on abelian varieties and their duals, such as the
[Cassels–Tate pairing](../../NumberTheory/arithmetic-geometry/cassels-tate-pairing/construction-of-the-cassels-tate-pairing/cassels-tate-pairing-of-an-abelian-variety.md),
be applied to an elliptic curve.

Let $E$ be an elliptic curve over a field $K$, given by a nonsingular Weierstrass equation, with origin the point
$O$ at infinity, and let $\bar K$ be an algebraic closure of $K$.

1. $E$, with the chord-and-tangent group law, is an
   [abelian variety](../abelian-varieties/abelian-schemes/abelian-scheme.md) of dimension $1$ over $K$ with zero $O$.
2. The line bundle $L = \mathcal{O}_E((O))$ of the $K$-rational divisor $(O)$ is ample, and the homomorphism
   $\varphi_L \colon E \to E^\vee$ to the [dual abelian variety](../abelian-varieties/rigidity-line-bundles-and-duality/dual-abelian-variety.md),
   $P \mapsto t_P^* L \otimes L^{-1}$, is an isomorphism of abelian varieties over $K$: a principal
   [polarization](../abelian-varieties/rigidity-line-bundles-and-duality/polarization.md) of $E$, coming from a line bundle on $E$ over $K$. For $P \in E(\bar K)$,
   $t_P^* \mathcal{O}_E((O)) = \mathcal{O}_E((-P))$ and $\varphi_L(P)$ is the class of $(-P) - (O)$ in
   $\operatorname{Pic}^0(E_{\bar K}) = E^\vee(\bar K)$.

Consequently $\varphi_L$ induces isomorphisms of $\operatorname{Gal}(\bar K/K)$-modules $E(\bar K) \to E^\vee(\bar K)$, of
groups $H^1(K, E) \to H^1(K, E^\vee)$ and, for a number field $K$, $\text{Ш}(K, E) \to \text{Ш}(K, E^\vee)$; and it
carries the Weil pairing $e_n$ on $E[n] \times E^\vee[n]$ to a pairing on $E[n]$.

## Expansion

The remaining results are:

- smoothness over $K$ of the projective Weierstrass cubic of nonzero discriminant;
- the group scheme structure over $K$ with identity $O$ whose addition and inverse on points over every
  extension field agree with the chord-and-tangent law (item 1; Milne, *Abelian Varieties*,
  Introduction, pp. 1–2, over an algebraically closed field);
- the degree and pullback formulas for point divisors on smooth projective curves: a rational point has
  degree $1$, and an isomorphism pulls its associated line bundle back to that of the inverse image point;
- the identification of $\mathcal{O}_E(3(O))$ with the hyperplane bundle of the Weierstrass embedding
  (Milne, *Abelian Varieties*, Example I.6.5, p. 30);
- the ampleness of a line bundle on a projective curve over a field if some positive tensor power is very ample
  (for $(O)$, Milne, *Abelian Varieties*, Example I.6.5, p. 30);
- positivity of the degree of every isogeny of abelian varieties over a field.

## Depends on

- [The projective Weierstrass curve](weierstrass-equations-and-coordinates/elliptic-curves-in-projective-coordinates/projective-scheme.md), for the plane cubic
- [The zero section of the projective Weierstrass scheme](weierstrass-equations-and-coordinates/elliptic-curves-in-projective-coordinates/zero-section.md), for the point at infinity
- [Is Ample Line](../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md), for ampleness on a Noetherian scheme
- [Abelian scheme](../abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties
- [Dual abelian variety](../abelian-varieties/rigidity-line-bundles-and-duality/dual-abelian-variety.md), for $E^\vee$, $E^\vee(\bar K) = \operatorname{Pic}^0(E_{\bar K})$ and $\varphi_L$ (its items 1 and 2)
- [Polarization](../abelian-varieties/rigidity-line-bundles-and-duality/polarization.md), for principal polarizations
- [Cohomology of a profinite group with discrete coefficients](../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/discrete-coefficients/cohomology-with-discrete-coefficients.md), for the first cohomology group of a Galois module
- [The Shafarevich–Tate and Selmer groups of an abelian variety](../../NumberTheory/arithmetic-geometry/cassels-tate-pairing/selmer-and-shafarevich-tate-groups/selmer-and-shafarevich-tate-groups.md), for the kernels of localization over a number field (item 3)
- [Finite locally free group schemes and Cartier duality](../abelian-varieties/deformations-and-p-divisible-groups/finite-locally-free-group-schemes-and-cartier-duality.md), for the evaluation pairing with the Cartier dual (item 2)

## Proof depends on

- [A Weierstrass cubic over a field is an integral proper curve](weierstrass-equations-and-coordinates/weierstrass-curves/a-weierstrass-cubic-over-a-field-is-an-integral/is-integral-is-proper-dim-one-dense-affi.md), for properness and dimension one
- [Geometric irreducibility](weierstrass-equations-and-coordinates/elliptic-curves-in-projective-coordinates/geometrically-irreducible-projective-sch.md), for irreducibility after field extension
- [Nonsingular of Δ ne zero](weierstrass-equations-and-coordinates/weierstrass-curves/singular-points-of-weierstrass-cubics/nonsingular-of-ne-zero.md), for nonsingularity of the projective points when the discriminant is nonzero
- [Over a field, the affine chart is the complement of the point at infinity](weierstrass-equations-and-coordinates/elliptic-curves-in-projective-coordinates/range-zero-section-eq-compl-basic-open.md), for the support of the hyperplane section at infinity
- [`ord_O w = 3`](weierstrass-equations-and-coordinates/invariant-differential-at-infinity-proof/add-val-w-at-infinity.md), for the vanishing order of the local equation of the line at infinity
- [Functions with a pole of order at most three at infinity](weierstrass-equations-and-coordinates/weierstrass-curves/functions-with-a-pole-of-order-at-most-three-at/valuation-at-infinity-le-exp-three-iff.md), for the functions with pole order at most three at infinity
- [Line bundles on abelian varieties](../abelian-varieties/rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), for Mumford's Riemann–Roch theorem $\chi(\mathcal{O}(D)) = (D^g)/g!$ and $\deg \varphi_L = \chi(L)^2$ (item 2), and the degree-zero convention for non-isogenies (item 4)
- [Dual abelian variety](../abelian-varieties/rigidity-line-bundles-and-duality/dual-abelian-variety.md), for $\varphi_L$ being an isogeny when $L$ is ample and for the Cartier duality of $E[n]$ and $E^\vee[n]$ (items 2 and 3)
- [Isogenies of abelian schemes](../abelian-varieties/isogenies-of-abelian-schemes.md), for flatness of an isogeny $f$ and its degree as the rank of $f_* \mathcal{O}$ (item 1)
- [The rank-one criterion for finite flat morphisms](../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphisms-and-their-rank/is-iso-iff-finrank-eq.md), for the equivalence between rank one everywhere and being an isomorphism
- [Continuous cohomology](../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/continuous-cohomology.md), for the maps induced by changes of group and coefficients

## Sources

- J. S. Milne, *Elliptic Curves*, BookSurge, 2006, <https://www.jmilne.org/math/Books/ectext6.pdf>: Chapter I,
  Proposition 4.10, p. 35 (for a nonsingular projective curve $C$ of genus $1$ and $O \in C(k)$, the map
  $P \mapsto [P] - [O] \colon C(k) \to \operatorname{Pic}^0(C)$ is bijective), with the paragraph after it (the group
  structure it defines is the chord-and-tangent one).
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), <https://www.jmilne.org/math/CourseNotes/AV.pdf>:
  Introduction, pp. 1–3 (the equivalent definitions of an elliptic curve, pp. 1–2, and "In the case of an elliptic
  curve, $E^\vee = E$", p. 3); Chapter I, Example 6.5, p. 30 (the divisor of the zero element is ample).
- B. Poonen and M. Stoll, *The Cassels-Tate pairing on polarized abelian varieties*, Ann. of Math. (2) 150 (1999),
  1109–1149, doi:10.2307/121064: Introduction, p. 1110 (for an elliptic curve the pairing on $\text{Ш}(E)$ is
  alternating, by Cassels), and §2, p. 1114 (the convention $\varphi_L(a) = t_a^* L \otimes L^{-1}$, and principal
  polarizations as polarizations that are isomorphisms).
