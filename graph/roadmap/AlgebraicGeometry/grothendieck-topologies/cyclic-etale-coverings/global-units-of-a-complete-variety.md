# Global units of a complete connected variety over a separably closed field

Let $k$ be a separably closed field, $V$ a complete connected variety over $k$, a geometrically
reduced separated scheme of finite type over $k$ that is proper over $k$, and $n \ge 1$ an integer
not divisible by the characteristic of $k$. Then $H^0(V, \mathcal{O}_V) = k$, so
$H^0(V, \mathcal{O}_V^\times) = k^\times$, and every element of $k^\times$ is an $n$-th power.

As $k$ is separably closed and $V$ is connected,
$V$ is geometrically connected over $k$
([A connected scheme over a separably closed field is geometrically connected](../../schemes-and-morphisms/schemes-and-varieties-over-a-field/geometric-properties-of-schemes-over-a-field/connected-scheme-over-separably-closed-field.md)).
So $V$ is proper, geometrically reduced and geometrically connected over $k$, and
$H^0(V, \mathcal{O}_V) = k$
([Global sections of a proper, geometrically reduced and geometrically connected scheme over a field](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-schemes-over-a-field/global-sections-of-a-proper-geometrically-reduced-connected-scheme.md)).
The units of this ring are $k^\times$. Finally $n$ is invertible in $k$, as the characteristic of
$k$ does not divide it, so every element of the separably closed field $k$ is an $n$-th power:
this is Mathlib's `IsSepClosed.exists_pow_nat_eq`, in `Mathlib.FieldTheory.IsSepClosed`, which
asks only that the image of $n$ in $k$ be nonzero.

## Depends on

- [Separably closed field](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extensions-over-separably-closed-field/root-tests-for-separably-closed-fields/splitting-separable-polynomials.md)
- [Geometrically reduced variety over a field](../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md),
  for varieties over a field

## Proof depends on

- [A connected scheme over a separably closed field is geometrically connected](../../schemes-and-morphisms/schemes-and-varieties-over-a-field/geometric-properties-of-schemes-over-a-field/connected-scheme-over-separably-closed-field.md),
  for the geometric connectedness of $V$
- [Global sections of a proper, geometrically reduced and geometrically connected scheme over a field](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-schemes-over-a-field/global-sections-of-a-proper-geometrically-reduced-connected-scheme.md),
  for $H^0(V, \mathcal{O}_V) = k$
- [Taking nth roots when the exponent is nonzero in the field](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extensions-over-separably-closed-field/root-tests-for-separably-closed-fields/taking-nth-roots.md)

## Sources

- The Stacks Project, read online at <https://stacks.math.columbia.edu> on 12 December 2026:
  Lemma 33.7.6 (Tag 0363), <https://stacks.math.columbia.edu/tag/0363>, for the geometric
  connectedness of a connected scheme over a separably closed field, and Lemma 33.9.3, item 7
  (Tag 0BUG), <https://stacks.math.columbia.edu/tag/0BUG>, for $H^0(V, \mathcal{O}_V) = k$.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: the conventions concerning algebraic geometry,
  p. v (a variety is a geometrically reduced separated scheme of finite type).
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé XI, Corollaire 6.6, p. 235, which states the $n$-divisibility of the global units for a
  reduced scheme proper over an algebraically closed field.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842:
  `IsSepClosed.exists_pow_nat_eq`, in `Mathlib.FieldTheory.IsSepClosed`, for the $n$-th roots in a
  separably closed field when $n$ is nonzero in it.
