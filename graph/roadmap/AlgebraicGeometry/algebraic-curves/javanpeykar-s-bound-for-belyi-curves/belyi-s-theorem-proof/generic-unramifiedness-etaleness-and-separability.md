# Generic unramifiedness, étaleness, and separability

Let $k$ be a [field](../../../../Algebra/rings-and-fields/field.md) and let $f \colon X \to Y$ be a nonconstant morphism of
[smooth](../../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md) [curves](curve-over-a-field.md) over $k$. Write $k(X)$ and $k(Y)$ for
the function fields of $X$ and $Y$, with the extension $k(X)/k(Y)$ induced by
$f$. The following conditions are equivalent:

1. There exists a nonempty open $U \subset X$ such that
   $f|_U \colon U \to Y$ is unramified.
2. There exists a nonempty open $U \subset X$ such that
   $f|_U \colon U \to Y$ is [étale](../../../schemes-and-morphisms/etale-morphism-of-schemes.md).
3. The extension $k(X)/k(Y)$ is [finite](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
   [separable](../../../../FieldTheory/extensions-and-closure/separable-extension.md).

## Depends on

- [Curve over a field](curve-over-a-field.md)
- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-extension.md)
- [Smooth morphisms of schemes](../../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Étale morphisms of schemes](../../../schemes-and-morphisms/etale-morphism-of-schemes.md)
- [Degree of a field extension](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Flat morphisms of schemes](../../../schemes-and-morphisms/flat-morphism-of-schemes.md)

## Expansion

- Prove that a nonconstant morphism $f\colon X\to Y$ of curves over $k$ is dominant, induces a finite extension $k(X)/k(Y)$, and is [flat](../../../schemes-and-morphisms/flat-morphism-of-schemes.md) (Stacks, Lemma 53.2.3, Tag 0CCK).
- Prove that a flat morphism locally of finite presentation is étale at a point if and only if it is unramified at that point (Stacks, Tag 02GV).
- Prove that if $k(X)/k(Y)$ is finite separable then $f$ is smooth on a nonempty open subscheme of $X$ (used without proof in Stacks, proof of Lemma 53.12.1, citing Tag 07ND).
- Define nonconstant morphisms of curves (used without definition in Stacks, Lemma 53.12.1, Tag 0C1C).
- Define dominant morphisms of schemes (used without definition in Stacks, Lemma 53.12.1, Tag 0C1C).
- Define the function field of an integral scheme (used without definition in Stacks, Lemma 53.12.1, Tag 0C1C).
- Define open subschemes of a scheme (used without definition in Stacks, Lemma 53.12.1, Tag 0C1C).
- Define unramified morphisms of schemes (used without definition in Stacks, Lemma 53.12.1, Tag 0C1C).

## Sources

- The Stacks project, Algebraic Curves, Lemma 53.12.1 (Tag 0C1C),
  conditions (3)–(5) and their proof,
  <https://stacks.math.columbia.edu/tag/0C1C>, pinned at commit
  cc65210074bb683131f64e0961288688f7791920.
- The Stacks project, Algebraic Curves, Lemma 53.2.3 (Tag 0CCK), statement
  and proof, <https://stacks.math.columbia.edu/tag/0CCK>, at the same pinned
  commit.
