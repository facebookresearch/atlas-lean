# The maximal unramified subextension of a Galois extension is Galois

Let $A$ be a commutative ring and $L/K$ a Galois extension, not necessarily finite, such that the map $A \to L$ factors as $A \to K \to L$. Then the maximal unramified subextension $M$ of $L/K$ relative to $A$ is Galois over $K$.

For a field $K$ complete for a discrete valuation, with valuation ring $\mathcal{O}_K$, a separable closure $K^s$ of $K$ and $A = \mathcal{O}_K$, $M$ is the maximal unramified extension $K^{\mathrm{ur}}$ of $K$ in $K^s$, so $K^{\mathrm{ur}}/K$ is Galois.

## Depends on

- [Maximal unramified subextension](../../../../../../../discriminants-ramification/maximal-unramified-subextension/maximal-unramified-subextension.md), for $M$

## Proof depends on

- [The maximal unramified subextension is stable under automorphisms](../../../../../../../discriminants-ramification/maximal-unramified-subextension/map-maximal-unramified-subextension.md), for $\sigma(M) = M$ for every $\sigma \in \operatorname{Gal}(L/K)$

An intermediate field of the normal extension $L/K$ that every element of $\operatorname{Gal}(L/K)$ maps onto itself is normal over $K$ (Mathlib's `IntermediateField.normal_iff_forall_map_eq'`), and $M$ is separable over $K$ because $L$ is.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3.2, p. 24, $K^{\mathrm{ur}}$ as the union of the finite Galois unramified extensions of $K$ in $K^s$, "the
  maximal unramified … extensions of $K$ contained in $K^s$".
- J. S. Milne, *Algebraic Number Theory* (v3.08, 2020), <https://www.jmilne.org/math/CourseNotes/ANT.pdf>:
  Corollaries 7.51 and 7.52, p. 128, the largest unramified extension of $K$ in an algebraic extension and
  $K^{\mathrm{un}}$ (for $K$ and its residue field perfect).
