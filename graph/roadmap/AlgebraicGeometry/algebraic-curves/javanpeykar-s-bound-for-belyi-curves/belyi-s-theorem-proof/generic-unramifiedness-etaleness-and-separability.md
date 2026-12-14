# Generic unramifiedness, étaleness, and separability

Let $k$ be a field and let $f \colon X \to Y$ be a nonconstant morphism of
smooth [curves](curve-over-a-field.md) over $k$. Write $k(X)$ and $k(Y)$ for
the function fields of $X$ and $Y$, with the extension $k(X)/k(Y)$ induced by
$f$. The following conditions are equivalent:

1. There exists a nonempty open $U \subset X$ such that
   $f|_U \colon U \to Y$ is unramified.
2. There exists a nonempty open $U \subset X$ such that
   $f|_U \colon U \to Y$ is étale.
3. The extension $k(X)/k(Y)$ is finite
   [separable](../../../../FieldTheory/extensions-and-closure/separable-extension.md).

## Depends on

- [Curve over a field](curve-over-a-field.md)
- [Separable extension](../../../../FieldTheory/extensions-and-closure/separable-extension.md)
- [Smooth morphisms of schemes](../../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Étale morphisms of schemes](../../../schemes-and-morphisms/etale-morphism-of-schemes.md)

## Proof depends on

- Stacks, Lemma 53.12.1 (Tag 0C1C), conditions (3), (4), and (5) in the
  source's numbering.
- [Flat morphisms of schemes](../../../schemes-and-morphisms/flat-morphism-of-schemes.md), for the automatic-flatness result of Lemma 53.2.3.
- Stacks, Lemma 53.2.3 (Tag 0CCK), the proof's dominance step for a
  nonconstant morphism of curves and its automatic-flatness result.
- Morphisms, Lemma 29.37.16, cited in the proof of Tag 0C1C for the
  equivalence between unramifiedness and étaleness in the presence of flatness.
- Algebra, Lemma smooth-at-generic-point, cited in the proof of Tag 0C1C
  for the equivalence between conditions (5) and (4).

## Expansion

Condition 3 presupposes the extension $k(X)/k(Y)$, which exists for nonconstant $f$ (Stacks, Lemma 53.2.3, Tag 0CCK).

State and prove the cited flatness and generic-point results, including
Morphisms, Lemma 29.37.16, and Algebra, Lemma smooth-at-generic-point.
Complete the details of the equivalence between conditions (5) and (4)
that the proof of Stacks, Tag 0C1C, leaves to the cited Algebra lemma.

For Stacks, Tag 0CCK, provide the cited results on local rings of normal
curves, injectivity for dominant morphisms between integral schemes, and
flatness of torsion-free modules over valuation rings.

Provide definition pages for nonconstant and dominant morphisms, function
fields, finite field extensions, open subsets, unramified morphisms, and
the concepts used by the cited flatness results.

## Sources

- The Stacks project, Algebraic Curves, Lemma 53.12.1 (Tag 0C1C),
  conditions (3)–(5) and their proof,
  <https://stacks.math.columbia.edu/tag/0C1C>, pinned at commit
  cc65210074bb683131f64e0961288688f7791920.
- The Stacks project, Algebraic Curves, Lemma 53.2.3 (Tag 0CCK), statement
  and proof, <https://stacks.math.columbia.edu/tag/0CCK>, at the same pinned
  commit.
