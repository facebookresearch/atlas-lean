# Connected components and primitive global idempotents

Let $X$ be proper over a field $k$, and put $A=H^0(X,\mathcal O_X)$. Each connected
component $C$ of $X$ is open and closed. Sending $C$ to the section equal to $1$ on
$C$ and $0$ on its complement gives a bijection from the connected components of $X$
to the primitive idempotents of $A$. Here a primitive idempotent is a nonzero element
$e$ with $e^2=e$ that is not a sum of two nonzero idempotents whose product is zero.

## Depends on

- [Proper morphisms](../proper-scheme-morphisms.md)
- [Global sections](../../../../Geometry/ringed-spaces/sheafed-spaces/global-sections.md)
- [Idempotents](../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotent-element.md)

## Proof depends on

- [Idempotents and open-and-closed subsets of an affine spectrum](../../../../RingTheory/ideals-and-constructions/products-of-rings-and-fields/idempotents-and-decompositions/idempotents-and-clopen-subsets.md),
  for the correspondence on affine opens of $X$.

## Expansion

Separate the correspondence between open-and-closed subsets and idempotents, using
sections on complementary opens, from the topological step that connected components
are open in the Noetherian space underlying $X$.

## Sources

- The Stacks Project, online edition of 19 December 2026, [Lemma 33.9.3, Tag 0BUG](https://stacks.math.columbia.edu/tag/0BUG),
  proof of (2), from the decomposition into two open subschemes through the identification
  of primitive idempotents (not read; unverified)
- Mathlib, [AlgebraicGeometry.IsNoetherian.noetherianSpace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Noetherian.lean#L316),
  for the topology of a Noetherian scheme.
