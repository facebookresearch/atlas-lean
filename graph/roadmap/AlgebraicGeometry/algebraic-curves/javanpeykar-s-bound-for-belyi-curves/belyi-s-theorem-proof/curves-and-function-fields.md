# Curves and function fields

Let $k$ be a [field](../../../../Algebra/rings-and-fields/field.md). The following categories are canonically equivalent:

1. The category of finitely generated field extensions $K/k$ of [transcendence degree](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-degree.md) $1$.
2. The category of curves and dominant rational maps.
3. The category of [normal](../../../varieties-and-projective-geometry/topological-reconstruction-of-varieties/is-normal-scheme.md) projective curves and nonconstant morphisms.
4. The category of nonsingular projective curves and nonconstant morphisms.
5. The category of regular projective curves and nonconstant morphisms.
6. The category of normal proper curves and nonconstant morphisms.

Here a curve is a [variety](../../../varieties-and-projective-geometry/birational-maps-and-the-cremona-group/variety.md) of dimension $1$ over $k$. A morphism of varieties is constant if its
image consists of a single point.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Normal scheme](../../../varieties-and-projective-geometry/topological-reconstruction-of-varieties/is-normal-scheme.md)
- [Integral variety over a field](../../../varieties-and-projective-geometry/birational-maps-and-the-cremona-group/variety.md)
- [Transcendence degree](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-degree.md)

## Expansion

- Prove the equivalence of (1) and (2) from Varieties, Theorem, Tag 0BXN and Lemma, Tag 0A21, as cited in the source proof.
- Prove that the categories in (3), (4), (5) and (6) are the same, from Properties, Definition, Tag 02IS and Lemmas, Tags 0569 and 0BX2, and Varieties, Lemmas, Tags 0B8Y and 0A26, as cited in the source proof.
- Prove that the functor (5) $\to$ (1) is fully faithful, from Lemmas, Tags 0BXY and 0BXZ of Section 53.2, as cited in the source proof.
- Prove that every $K/k$ in (1) is the function field of a [normal](../../../varieties-and-projective-geometry/topological-reconstruction-of-varieties/is-normal-scheme.md) projective curve, from Varieties, Lemmas, Tags 0BXR, 0BXW and 0BXV and Morphisms, Lemma, Tag 0BXB, as cited in the source proof.

## Sources

- The Stacks Project, `curves.tex` at revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Section 53.2 _Curves and function fields_ (Tag 0BXX), Theorem 53.2.6 (Tag 0BY1), <https://stacks.math.columbia.edu/tag/0BY1>.
