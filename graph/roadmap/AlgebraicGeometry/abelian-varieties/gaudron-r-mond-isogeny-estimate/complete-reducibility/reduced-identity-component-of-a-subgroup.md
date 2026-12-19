# Reduced identity component of a closed subgroup of an abelian variety

Let $A$ be an [abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a
perfect field $k$, $G$ a closed subgroup scheme of $A$, and $G^0$ the connected component of $G$ that
contains $0$, an open and closed subscheme of $G$. Then the reduced closed subscheme $(G^0)_{\mathrm{red}}$
of $A$ on the underlying space of $G^0$ is an
[abelian subvariety](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md) of $A$; in particular
$\dim (G^0)_{\mathrm{red}} = \dim G^0$.

The perfect field is used in the argument below, to make $(G^0)_{\mathrm{red}}$ geometrically
reduced; over an imperfect field this is not obvious, as Milne notes, and his revised article proves
the statement for any field $k$ through the Zariski density of the torsion points of order prime to
the characteristic.

## Expansion


The [torsion density lemma](prime-to-characteristic-torsion-is-zariski-dense.md) and the [separable descent lemma](abelian-subvarieties-descend-to-finite-separable-extensions.md) are the inputs to Milne's argument over an imperfect field (§12, pp. 19–20).

The perfect-field route still needs:

- the identity component $G^0$ of a group scheme $G$ of finite type over a field: an open and closed
  subgroup scheme, geometrically connected, as it is connected and has the rational point $0$;
- over a perfect field, the reduced subscheme $H = (G^0)_{\mathrm{red}}$ is geometrically reduced
  ([reduced schemes over a perfect field are geometrically reduced](../../../schemes-and-morphisms/schemes-and-varieties-over-a-field/geometric-properties-of-schemes-over-a-field/of-is-reduced-of-perfect-field.md)),
  so $H \times_k H$ is reduced, the group law and the inverse of $G^0$ map $H \times_k H$ and $H$ into
  $H$, and $H$ is a closed subgroup scheme, as `AlgebraicGeometry.grpObjNilradicalSubscheme` and
  `AlgebraicGeometry.isMonHom_nilradicalSubschemeι` state for a group scheme over a perfect field,
  with `AlgebraicGeometry.isReduced_pullback_of_perfectField` for $H \times_k H$;
- a reduced group scheme locally of finite type over a perfect field is smooth, which
  `AlgebraicGeometry.smooth_of_grpObj_of_isReduced_of_perfectField` states;
- $H$ is then smooth, proper as a closed subscheme of the proper $A$, commutative as $A$ is, and has
  geometrically connected fibre, so it is an abelian variety.

## Depends on

- [Abelian Scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties over $k$
- [Quotient of an abelian variety by an abelian subvariety](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md),
  for abelian subvarieties

## Proof depends on

- [Reduced schemes over a perfect field are geometrically reduced](../../../schemes-and-morphisms/schemes-and-varieties-over-a-field/geometric-properties-of-schemes-over-a-field/of-is-reduced-of-perfect-field.md),
  for $(G^0)_{\mathrm{red}}$ over the perfect field $k$
- [Prime-to-characteristic torsion is Zariski dense in an abelian variety](prime-to-characteristic-torsion-is-zariski-dense.md), for the density input to Milne's argument over an imperfect field
- [Abelian subvarieties descend to finite separable extensions](abelian-subvarieties-descend-to-finite-separable-extensions.md), for descending the reduced subgroup constructed over an algebraic closure

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the proof of Proposition 10.1 and its
  footnote 10, p. 42 (the identity component of the kernel is an abelian variety, which requires
  proof when $k$ is not perfect); the paragraph on endomorphisms of a simple abelian variety and its
  footnote 11, p. 43.
- J. S. Milne, "Abelian varieties", revised version of 2 January 2022,
  <https://www.jmilne.org/math/xnotes/AVs.pdf>: §12, the proof of Proposition 12.1 ("When $k$ is
  perfect, $B'$ is obviously an abelian variety"), p. 19, and the three lemmas after it, pp. 19–20,
  the last of which states that $G_{\mathrm{red}}$ is an abelian variety for a connected closed
  subgroup scheme $G$ of an abelian variety.
