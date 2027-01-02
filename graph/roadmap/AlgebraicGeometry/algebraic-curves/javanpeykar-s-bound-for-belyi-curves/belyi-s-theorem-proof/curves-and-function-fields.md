# Curves and function fields

Let $k$ be a [field](../../../../Algebra/rings-and-fields/field.md). The following categories are canonically equivalent:

1. The opposite of the category of finitely generated field extensions $K/k$ of [transcendence degree](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-degree.md) $1$ and $k$-algebra homomorphisms.
2. The category of curves and dominant rational maps.
3. The category of normal projective curves and nonconstant morphisms.
4. The category of nonsingular projective curves and nonconstant morphisms.
5. The category of regular projective curves and nonconstant morphisms.
6. The category of normal proper curves and nonconstant morphisms.

Here a curve is a variety of dimension $1$ over $k$. A morphism of varieties is constant if its
image consists of a single point. The category in (1) has reversed arrows because a dominant
rational map $X \to Y$ induces the $k$-algebra homomorphism $k(Y) \to k(X)$ of function fields.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Transcendence degree](../../../../FieldTheory/transcendental-extensions/transcendence-bases-and-transcendence-degree/transcendence-degree.md)

## Proof depends on

None.

## Expansion

- Prove the equivalence of (1) and (2) (The Stacks project authors, 2026, proof of Theorem 53.2.6, Tag 0BY1).
- Prove that the categories in (3), (4), (5) and (6) are the same (The Stacks project authors, 2026, proof of Theorem 53.2.6, Tag 0BY1).
- Prove that the functor (5) $\to$ (1), which sends $X$ to $k(X)$ and $X \to Y$ to the pullback $k(Y) \to k(X)$ read as an arrow of the opposite category, is fully faithful (The Stacks project authors, 2026, proof of Theorem 53.2.6, Tag 0BY1).
- Prove that every $K/k$ in (1) is the function field of a normal projective curve (The Stacks project authors, 2026, proof of Theorem 53.2.6, Tag 0BY1).

## Sources

- The Stacks Project, `curves.tex` at revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Section 53.2 _Curves and function fields_ (Tag 0BXX), Theorem 53.2.6 (Tag 0BY1), <https://stacks.math.columbia.edu/tag/0BY1>.
