# Generic unramifiedness, étaleness, and separability

Let $k$ be a [field](../../../../Algebra/rings-and-fields/field.md) and let $f \colon X \to Y$ be a nonconstant morphism, that is, one whose image is not a single point, of
[smooth](../../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md) [curves](curve-over-a-field.md) over $k$. Write $k(X)$ and $k(Y)$ for
the function fields of $X$ and $Y$, the local rings at their generic points, with the extension $k(X)/k(Y)$ induced by
$f$. The following conditions are equivalent:

1. There exists a nonempty open $U \subset X$ such that
   $f|_U \colon U \to Y$ is unramified, that is, locally of finite type with sheaf of relative differentials $\Omega_{U/Y}=0$.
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

- Define a morphism of schemes to be *dominant* if its image is dense in the target (Vakil, 2025, §7.5, p. 217).
- Prove that a nonconstant morphism $f\colon X\to Y$ of curves over $k$ is dominant (stated without proof in The Stacks project authors, 2026, Tag 0CCK, proof of Lemma 53.2.3).
- Prove that the extension $k(X)/k(Y)$ induced by a nonconstant morphism of curves over $k$ is finite (used without proof in The Stacks project authors, 2026, Tag 0C1C, proof of Lemma 53.12.1).
- Prove that a nonconstant morphism of curves over $k$ with normal target is [flat](../../../schemes-and-morphisms/flat-morphism-of-schemes.md) (The Stacks project authors, 2026, Tag 0CCK).
- Prove that a flat morphism locally of finite presentation is étale at a point if and only if it is unramified at that point (The Stacks project authors, 2026, Tag 02GV).
- Prove that if $k(X)/k(Y)$ is finite separable then $f$ is smooth on a nonempty open subscheme of $X$ (stated without proof in The Stacks project authors, 2026, Tag 0C1C, proof of Lemma 53.12.1).
- Prove that a smooth curve over $k$ is normal (used without proof in The Stacks project authors, 2026, Tag 0C1C, proof of Lemma 53.12.1).
- Prove that if $f$ is smooth at the generic point of $X$, then $f$ is étale on a nonempty open subscheme of $X$ (used without proof in The Stacks project authors, 2026, Tag 0C1C, proof of Lemma 53.12.1).

## Sources

- The Stacks project, Algebraic Curves, Lemma 53.12.1 (Tag 0C1C),
  conditions (3)–(5) and their proof,
  <https://stacks.math.columbia.edu/tag/0C1C>, pinned at commit
  cc65210074bb683131f64e0961288688f7791920.
- The Stacks project, Algebraic Curves, Lemma 53.2.3 (Tag 0CCK), statement
  and proof, <https://stacks.math.columbia.edu/tag/0CCK>, at the same pinned
  commit.
- The Stacks project, Algebra, Lemma 10.140.9 (Tag 07ND), <https://stacks.math.columbia.edu/tag/07ND>, at the same pinned commit.
- R. Vakil, *The Rising Sea: Foundations of Algebraic Geometry*, draft of October 21, 2025, <https://math.stanford.edu/~vakil/216blog/FOAGoct2125public.pdf>, §7.5, p. 217.
