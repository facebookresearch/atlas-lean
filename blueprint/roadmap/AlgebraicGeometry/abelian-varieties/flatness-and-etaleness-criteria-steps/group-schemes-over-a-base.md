# Group schemes over a base

Let $S$ be a scheme. A group scheme over $S$ is a scheme $G$ over $S$ with a morphism
$m \colon G \times_S G \to G$ over $S$ such that, for every scheme $T$ over $S$, the map
$G(T) \times G(T) \to G(T)$ induced by $m$ is a group law; equivalently, a group object in the
category of schemes over $S$. A homomorphism of group schemes over $S$ is a morphism over $S$
compatible with the multiplications. A group scheme is smooth, flat or separated when its structure
morphism to $S$ is, and of finite type over a field $k$ when $S = \operatorname{Spec} k$ and its
structure morphism is of finite type.

## Expansion

Statement prerequisites:

- [Smooth morphisms of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md),
  for smooth group schemes
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphism-of-schemes.md), for flat
  group schemes

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Groupoid Schemes, Section 39.4 (Tag 022R), Definitions 39.4.1 and 39.4.5, and the two paragraphs after Definition 39.4.1 (the
  identity and inverse morphisms $e$ and $i$, which make $G$ a group object over $S$, and a
  homomorphism as a morphism over $S$ compatible with the multiplications).
